module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignSha2Pro
public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopMain
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Sha2Hash
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect
import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGen
import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopIdx

/-!
# SLH-DSA (SHA2) on x86-64, `sign`: the frame's body

Untrusted: everything here is checked by Lean. The frame of `sign` as the
hashes of the message see it (`signEnv`); `PRF_msg` and `H_msg` of SHA2's
category 1 as the code computes them (`prfMsg_sha2`, `hMsg_sha2`); and the
body of SHA2's frame (`body2_ok`): the prologue and the hash value after
`PK.seed`'s block (`pro2_ok`), `R` (`hashR_ok`), the digest (`hashD_ok`),
then what every family shares (`rest_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.SignTop

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.Shake (Arg oKgSave)
open VG.Impl.SlhDsa.X86_64.Sha2 (oHs oKp oIh oMb)
open VG.Proof.SlhDsa.X86_64.Sha2Hash (HEnv argW workR)
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk)
open VG.Proof.Pbkdf2.Md.X86_64.Calls (StreamOK)

/-! ## The specification -/

theorem prfMsg_sha2 {p : Params} (hf : p.family = .sha2) (hc : p.category = 1) (K rnd M : List Byte) :
    prfMsg p K rnd M = (Spec.Hmac.hmac Spec.Hmac.sha256 K (rnd ++ M)).take p.n := by
  simp only [prfMsg, hf, hc, ite_true]

theorem hMsg_sha2 {p : Params} (hf : p.family = .sha2) (hc : p.category = 1) (hm : 0 < p.m ∧ p.m ≤ 32)
    (R PK ROOT M : List Byte) :
    hMsg p R PK ROOT M =
      (Spec.Sha256.hash (R ++ PK ++ Spec.Sha256.hash (R ++ PK ++ ROOT ++ M) ++ [0, 0, 0, 0])).take p.m := by
  simp only [hMsg, hf, hc, ite_true, Spec.Mgf1.mgf1, Spec.Mgf1.sha256]
  rw [show (p.m + 32 - 1) / 32 = 1 by omega]
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-- Two disjoint regions within the address space are at most as long as it. -/
theorem len_add_le {a b : Addr} {n m : Nat} (hd : Region.Disjoint ⟨a, n⟩ ⟨b, m⟩) (ha : a.toNat + n ≤ 2 ^ 64)
    (hb : b.toNat + m ≤ 2 ^ 64) (hm : 0 < m) (hn : 0 < n) : n + m ≤ 2 ^ 64 := by
  refine Classical.byContradiction fun h => ?_
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · refine hd b ?_ ?_
    · show (b - a).toNat + 1 ≤ n
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]; omega
    · show (b - b).toNat + 1 ≤ m
      simp only [BitVec.sub_self, BitVec.toNat_zero]; omega
  · refine hd a ?_ ?_
    · show (a - a).toNat + 1 ≤ n
      simp only [BitVec.sub_self, BitVec.toNat_zero]; omega
    · show (a - b).toNat + 1 ≤ m
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]; omega

/-! ## The frame, as the hashes see it -/

/-- The frame's slot `d`, as `Ctx` has it. -/
abbrev SL.slot (L : SL) (d : Nat) : BitVec 64 := L.vals.getD (d / 8) 0

/-- The frame of `sign` in `Ctx L g m₀`, for the `g` and `m₀` of `G`: one
run's (`signEnv1`), or every run's, for its constant-time proof. -/
def signEnv (L : SL) (hL : L.Ok) (hst : 8 ≤ L.st) (G : (Reg → BitVec 64) → Mem → Prop) : HEnv where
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
  workFree h₁ h₂ := free_hi hL (by simp only [oHs] at h₁; simp only [Layout.oN]; omega)
    (by simp only [oHs] at h₂; omega) (.inr (by simp only [oHs] at h₁; rw [show oKgSave = 34080 from rfl]; omega))
  stkFree := below16_free hL hst
  stkWork := (hL.cs_scr.sub_left (SL.Ok.below_cs L (by omega) hL)).sub_right
    (Levels.sub_scr L.S (by simp only [oHs]; omega))
  stkScr := hL.cs_scr.sub_left (SL.Ok.below_cs L (by omega) hL)
  nS := hL.nS
  slot := L.slot
  slotOk := fun ⟨_, _, _, hc⟩ j h1 h9 => by
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hc.pScr, hc.pRnd, hc.pSig, hc.pCtxLen, hc.pCtx, hc.pLen, hc.pMsg, hc.pKey]

/-- One run's frame. -/
abbrev signEnv1 (L : SL) (hL : L.Ok) (hst : 8 ≤ L.st) (g : Reg → BitVec 64) (m₀ : Mem) : HEnv :=
  signEnv L hL hst fun g' m₀' => g' = g ∧ m₀' = m₀

theorem signEnv1_of {L : SL} {hL : L.Ok} {hst : 8 ≤ L.st} {g : Reg → BitVec 64} {m₀ : Mem} {t : State}
    (h : Ctx L g m₀ t) : (signEnv1 L hL hst g m₀).C t := ⟨g, m₀, ⟨rfl, rfl⟩, h⟩

theorem signEnv1_ctx {L : SL} {hL : L.Ok} {hst : 8 ≤ L.st} {g : Reg → BitVec 64} {m₀ : Mem} {t : State}
    (h : (signEnv1 L hL hst g m₀).C t) : Ctx L g m₀ t := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h; exact h

/-! ## The frame's pieces -/

section
variable {L : SL} (hL : L.Ok) (hst : 8 ≤ L.st) (G : (Reg → BitVec 64) → Mem → Prop)

include hL hst in
theorem k16 {r : Region} (h : L.STK.Disjoint r) : Region.Disjoint (below L.SP 16) r :=
  h.sub_left fun a ha => hL.cs_stk a (SL.Ok.below_cs L (by omega) hL a ha)

theorem env_rnd (hn16 : L.n = 16) :
    (signEnv L hL hst G).Piece (.slot Impl.SlhDsa.X86_64.Shake.fRnd) 16 L.rnd :=
  ⟨show 16 + 8 ≤ 72 by omega, fun _ ⟨_, _, _, hc'⟩ => hc'.pRnd, by decide,
    fun _ ⟨_, _, _, hc'⟩ => Covers.left (Covers.of_mem fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hc'.rd, ← hn16]; simp),
    by
      have := hL.sRnd.symm.sub_right (Levels.sub_scr L.S (o := oHs) (l := 1152) (by simp only [oHs]; omega))
      simp only [SL.RND, hn16] at this; exact this,
    by have := k16 hL hst hL.kRnd; simp only [SL.RND, hn16] at this; exact this⟩

theorem env_hdr : (signEnv L hL hst G).Piece .sp 2 L.SP :=
  ⟨trivial, fun _ _ => rfl, by decide,
    fun _ ⟨_, _, _, hc'⟩ => Covers.right (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨L.FR, by rw [hc'.wr]; simp, 0, by simp, by show 0 + 2 ≤ 72; omega⟩),
    by have := (hL.fr_scr (d := 0) (n := 2) (by omega)).sub_right
          (Levels.sub_scr L.S (o := oHs) (l := 1152) (by simp only [oHs]; omega))
       simp only [BitVec.add_zero] at this; exact this,
    (Offset.base_disjoint_below L.SP (by omega)).symm⟩

theorem env_ctx : ∀ t, (signEnv L hL hst G).C t → Covers [⟨L.slot 40, (L.slot 32).toNat⟩] (t.rd ++ t.wr) :=
  fun _ ⟨_, _, _, hc'⟩ => show Covers [⟨L.ctx, L.ctxLen.toNat⟩] _ from Covers.left (Covers.of_mem fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hc'.rd]; simp)

theorem env_msg : ∀ t, (signEnv L hL hst G).C t → Covers [⟨L.slot 56, (L.slot 48).toNat⟩] (t.rd ++ t.wr) :=
  fun _ ⟨_, _, _, hc'⟩ => show Covers [⟨L.msg, L.len.toNat⟩] _ from Covers.left (Covers.of_mem fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hc'.rd]; simp)

theorem env_sigW {p : Params} (hP : LP p L) (hsl : 32 ≤ p.sigLen) :
    ∀ t, (signEnv L hL hst G).C t → Covers [⟨L.sig, 32⟩] t.wr :=
  fun _ ⟨_, _, _, hc'⟩ => Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨L.SIG, by rw [hc'.wr]; simp, 0, by simp, by show 0 + 32 ≤ L.sigL; rw [hP.sigL]; omega⟩

theorem env_sig16 {p : Params} (hP : LP p L) (hsl : 32 ≤ p.sigLen) :
    (signEnv L hL hst G).Piece (.slot Impl.SlhDsa.X86_64.Shake.fSig) 16 L.sig := by
  have hsig16 : Region.Sub ⟨L.sig, 16⟩ L.SIG := Region.sub_prefix (by rw [hP.sigL]; omega)
  exact ⟨show 24 + 8 ≤ 72 by omega, fun _ ⟨_, _, _, hc'⟩ => hc'.pSig, by decide,
    fun _ ⟨_, _, _, hc'⟩ => Covers.right (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨L.SIG, by rw [hc'.wr]; simp, 0, by simp, by show 0 + 16 ≤ L.sigL; rw [hP.sigL]; omega⟩),
    (hL.sSig.symm.sub_left hsig16).sub_right (Levels.sub_scr L.S (by simp only [oHs]; omega)),
    (k16 hL hst hL.kSig).sub_right hsig16⟩

end

/-! ## The body -/

variable {L : SL} {g : Reg → BitVec 64} {m₀ : Mem}

theorem len_msg (hL : L.Ok) : L.len.toNat + 65536 ≤ 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos L.len.toNat with h | h
  · omega
  · have := len_add_le hL.sMsg.symm hL.nMsg hL.nS (by decide) h; omega

/-- The body of SHA2's frame: the signature of `slh_sign_internal`. -/
theorem body2_ok {p : Params} (h16 : p.n = 16) (hf2 : p.family = .sha2) (hcat : p.category = 1)
    (hm : 0 < p.m ∧ p.m ≤ 32) (hsl : 32 ≤ p.sigLen) {f : Impl.SlhDsa.X86_64.Sha2.Fns} (T : Thash4Impl p.family p.n)
    (ht : f.t4 = T.code) (W : Wots4.WotsFn p T f.wots) (F : ForsFn p (Impl.SlhDsa.X86_64.Shake.forsCode p f.toFns)) (hB : BP p L T F.stack)
    {so : Nat} (hso : so ≤ 560) (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
    (hcm : f.cCode.allInstrs (fun i => !loadsMxcsr i) = true)
    (hH : StreamOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 1024) (hF : f.hs.F = 32) (hD : f.hs.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x) {u : State} (hu : Pushed L g m₀ u) :
    WP isa (Impl.SlhDsa.X86_64.Sha2.signBody p f) u (BodyPost p L g m₀ u) := by
  have hP := hB.lp
  have hL := hB.ok
  have hn := hP.n
  have hn16 : L.n = 16 := hn.trans h16
  have hst8 : 8 ≤ L.st := by have := hB.st; omega
  have hfam : L.fam = .sha2 := hP.fam.trans hf2
  have hlm := len_msg hL
  have hcl := hL.ctxLt
  have e40 : L.slot 40 = L.ctx := rfl
  have e32 : L.slot 32 = L.ctxLen := rfl
  have e56 : L.slot 56 = L.msg := rfl
  have e48 : L.slot 48 = L.len := rfl
  have hsig : Region.Sub ⟨L.sig, 32⟩ L.SIG := Region.sub_prefix (by rw [hP.sigL]; exact hsl)
  have hsig16 : Region.Sub ⟨L.sig, 16⟩ L.SIG := Region.sub_prefix (by rw [hP.sigL]; omega)
  have shdr : Region.Disjoint ⟨L.SP, 2⟩ ⟨L.S, 65536⟩ := by
    have := hL.fr_scr (d := 0) (n := 2) (by omega); simpa only [BitVec.add_zero] using this
  unfold Impl.SlhDsa.X86_64.Sha2.signBody
  refine WP.assoc (WP.seq (WP.mono (pro2_ok hL hn h16 hfam hst8 hso hc hcm hu) fun t₁ ⟨hc₁, mx₁⟩ => ?_))
  -- `R`
  have hK₁ := hc₁.keys 1 (by decide)
  rw [show Layout.oKeys + 32 * 1 = Layout.oSkPrf from rfl, hn16] at hK₁
  refine WP.seq ((signEnv1 L hL hst8 g m₀).hashR_ok hH hS hWb hF h16 rfl hD hhash (env_rnd hL hst8 _ hn16)
    (by have := hL.sRnd.symm; simp only [SL.RND, hn16] at this; exact this) (env_hdr hL hst8 _) shdr
    (env_ctx hL hst8 _) hL.sCtx.symm (k16 hL hst8 hL.kCtx) (env_msg hL hst8 _) hL.sMsg.symm (k16 hL hst8 hL.kMsg)
    (by show 82 + L.ctxLen.toNat + L.len.toNat < 2 ^ 64; omega) (R := L.sig) (fun _ ⟨_, _, _, hc'⟩ => hc'.pSig)
    (env_sigW hL hst8 _ hP hsl) (hL.sSig.symm.sub_left hsig) ((k16 hL hst8 hL.kSig).sub_right hsig) (.inr (.inr hsig))
    (signEnv1_of hc₁) hK₁ fun t₂ hc₂' hR₂ hf₂ mx₂ => ?_)
  have hc₂ := signEnv1_ctx hc₂'
  -- the digest
  refine WP.seq ((signEnv1 L hL hst8 g m₀).hashD_ok hH hS hWb hF h16 rfl hD hhash
    (fR := Impl.SlhDsa.X86_64.Shake.fSig) (show 24 + 8 ≤ 72 by omega) (RA := L.sig) (env_sig16 hL hst8 _ hP hsl)
    (fun _ ⟨_, _, _, hc'⟩ => hc'.pSig) (hL.sSig.symm.sub_left hsig16) (env_hdr hL hst8 _) (env_ctx hL hst8 _)
    hL.sCtx.symm (k16 hL hst8 hL.kCtx) (env_msg hL hst8 _) hL.sMsg.symm (k16 hL hst8 hL.kMsg)
    (by show 50 + L.ctxLen.toNat + L.len.toNat < 2 ^ 64; omega)
    (free_hi hL (by decide) (by decide) (.inl (by decide))) hc₂' fun t₃ hc₃' hD₃ hf₃ mx₃ => ?_)
  have hc₃ := signEnv1_ctx hc₃'
  -- the rest
  have hx : ∀ {t : State}, Ctx L g m₀ t → ∀ {a : Addr} {n : Nat}, L.SCR.Disjoint ⟨a, n⟩ → L.STK.Disjoint ⟨a, n⟩ →
      L.SIG.Disjoint ⟨a, n⟩ → n ≤ 2 ^ 64 → bytesAt t.mem a n = bytesAt m₀ a n := fun {_} hc' {_} {_} hs hk hg hl =>
    hc'.bytesAt_eq hs hk hg hl
  have hM : ∀ {t : State}, Ctx L g m₀ t → bytesAt t.mem L.SP 2 ++ bytesAt t.mem (L.slot 40) (L.slot 32).toNat ++
      bytesAt t.mem (L.slot 56) (L.slot 48).toNat = Mp L m₀ := fun hc' => by
    rw [hc'.hdr, e40, e32, e56, e48, hx hc' hL.sCtx hL.kCtx hL.gCtx (by omega),
      hx hc' hL.sMsg hL.kMsg hL.gMsg (by omega)]
  have hR₃ : bytesAt t₃.mem L.sig 16 = bytesAt t₂.mem L.sig 16 :=
    bytesAt_frame hf₃ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (hL.sSig.symm.sub_left hsig16).sub_right (Levels.sub_scr L.S (by simp only [oHs]; omega))
      · exact (hL.sSig.symm.sub_left hsig16).sub_right (Levels.sub_scr L.S (by rw [show oMb = 38112 from rfl]; omega))
      · exact (hL.sSig.symm.sub_left hsig16).sub_right
          (Levels.sub_scr L.S (by rw [show Layout.oDigest = 30304 from rfl]; omega))
      · exact ((k16 hL hst8 hL.kSig).sub_right hsig16).symm) (by decide)
  have hrnd : bytesAt t₁.mem L.rnd 16 = bytesAt m₀ L.rnd 16 := by
    have := hx hc₁ (a := L.rnd) (n := L.n) hL.sRnd hL.kRnd hL.gRnd (by omega)
    rwa [hn16] at this
  have hR₂' : bytesAt t₂.mem L.sig 32 = Spec.Hmac.hmac Spec.Hmac.sha256 (bytesAt m₀ (L.sk + BitVec.ofNat 64 (16 * 1)) 16)
      (bytesAt t₁.mem L.rnd 16 ++ (bytesAt t₁.mem L.SP 2 ++ bytesAt t₁.mem (L.slot 40) (L.slot 32).toNat ++
        bytesAt t₁.mem (L.slot 56) (L.slot 48).toNat)) := by
    have := hR₂; simp only [List.append_assoc] at this ⊢; exact this
  have hRt : bytesAt t₂.mem L.sig 16 = prfMsg p (bytesAt m₀ (L.sk + BitVec.ofNat 64 (p.n * 1)) p.n)
      (bytesAt m₀ L.rnd p.n) (Mp L m₀) := by
    rw [prfMsg_sha2 hf2 hcat, h16, ← bytesAt_take' _ _ (show 16 ≤ 32 by decide), hR₂', hM hc₁, hrnd]
  refine rest_ok T ht W F hB hc₃ (by rw [h16, hR₃, hRt, h16]) ?_ (mx₁.trans (mx₂.trans mx₃))
  have hD₃' : bytesAt t₃.mem (at' L.S Layout.oDigest) 32 = Spec.Sha256.hash (bytesAt t₂.mem L.sig 16 ++
      bytesAt t₂.mem (at' L.S Layout.oPkSeed) 16 ++ Spec.Sha256.hash (bytesAt t₂.mem L.sig 16 ++
        bytesAt t₂.mem (at' L.S Layout.oPkSeed) 16 ++ bytesAt t₂.mem (at' L.S Layout.oPkRoot) 16 ++
        (bytesAt t₂.mem L.SP 2 ++ bytesAt t₂.mem (L.slot 40) (L.slot 32).toNat ++
          bytesAt t₂.mem (L.slot 56) (L.slot 48).toNat)) ++ [0, 0, 0, 0]) := by
    have := hD₃; simp only [List.append_assoc] at this ⊢; exact this
  have k2 := hc₂.keys 2 (by decide)
  have k3 := hc₂.keys 3 (by decide)
  rw [hn16] at k2 k3
  rw [show Layout.oKeys + 32 * 2 = Layout.oPkSeed from rfl] at k2
  rw [show Layout.oKeys + 32 * 3 = Layout.oPkRoot from rfl] at k3
  rw [hMsg_sha2 hf2 hcat hm, ← bytesAt_take' _ _ (show p.m ≤ 32 by omega), hD₃', h16, hR₃, hM hc₂, k2, k3]

end VG.Proof.SlhDsa.X86_64.SignTop
