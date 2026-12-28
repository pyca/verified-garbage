module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignTop
public import VerifiedGarbage.Proof.SlhDsa.X86.Sha2Mid
public import VerifiedGarbage.Proof.SlhDsa.X86.Sha2HashD
public import VerifiedGarbage.Impl.SlhDsa.X86.FnSha2
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

-- separate module: the body of SHA2's `sign`, apart from the kernel's checks of its blocks and its cleanup

/-!
# SLH-DSA (SHA2) on x86 (32-bit), `sign`: the body

Untrusted: everything here is checked by Lean. SHA2's `sign`
(`Impl.SlhDsa.X86.FnSha2.signCode`) is SHAKE's frame (`Shake.signWith`)
around SHAKE's prologue (`pro_piece`, which leaves `Ctx0`), the hash value
after `PK.seed`'s block (`Sha2.midState`, as `Sha2Mid` proves it in the
environment `menv`, from `Ctx0` to `Ctx`, whose table is that hash value),
`R = PRF_msg` (`Sha2.hashR`) and the digest `H_msg` (`Sha2.hashD`), as
`Sha2Hash` proves them in the environment `henv` of `Ctx` (the digest's
with the signature's first 16 bytes, `R`, pinned), and SHAKE's tail
(`signTail_piece`), over SLH-DSA-SHA2-128s's facts (`P2`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Sha2 (oHs oHw oKp oIh oMb)
open VG.Proof.MlKem.X86 (Piece P0 E0 Only LeafEnd)
open VG.Proof.SlhDsa.X86.Sha2Hash (HEnv hashLen)
open VG.Proof.SlhDsa.X86.Sha2Mid (MEnv)
open VG.Proof.Pbkdf2.Stream.X86 (HashOK)

theorem b256 (m : Mem) (a : Addr) (n : Nat) : Spec.Sha256.bytesAt m a n = bytesAt m a n := rfl

/-- What the proofs use of SLH-DSA-SHA2-128s. -/
structure P2 (p : Params) : Prop where
  pf : PF p
  n16 : p.n = 16
  fam : p.family = .sha2
  cat : p.category = 1
  m0 : 0 < p.m
  m32 : p.m ≤ 32

theorem P2.sha2 : P2 sha2_128s := ⟨PF.sha2, rfl, rfl, rfl, by decide, by decide⟩

/-- Two regions apart within the 32-bit address space are at most as long as it. -/
theorem len_add_le32 {a b : Addr} {n m : Nat} (hd : Region.Disjoint ⟨a, n⟩ ⟨b, m⟩) (ha : a.toNat + n ≤ 2 ^ 32)
    (hb : b.toNat + m ≤ 2 ^ 32) (hm : 0 < m) : n + m ≤ 2 ^ 32 := by
  refine Classical.byContradiction fun h => ?_
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · refine hd b ?_ ?_
    · show (b - a).toNat + 1 ≤ n
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]; omega_arith
    · show (b - b).toNat + 1 ≤ m
      simp only [BitVec.sub_self, BitVec.toNat_zero]; omega_arith
  · refine hd a ?_ ?_
    · show (a - a).toNat + 1 ≤ n
      simp only [BitVec.sub_self, BitVec.toNat_zero]; omega_arith
    · show (a - b).toNat + 1 ≤ m
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]; omega_arith

section
variable {p : Params} {stack : Nat} {s₀ : State}

theorem e1_48 (he : Ent p stack s₀) : 48 ≤ (E1 s₀).toNat := by
  have := he.e1; have := he.sp; have := he.st; omega_arith

theorem kb48 (he : Ent p stack s₀) : Region.Sub (below (E1 s₀) 48) (STK stack s₀) :=
  kb_stk he (by have := he.st; omega_arith)

/-- The message is shorter than the address space but `scratch`. -/
theorem msg_len (he : Ent p stack s₀) : (arg s₀ 2).toNat + 65536 ≤ 2 ^ 32 := by
  by_cases h0 : (arg s₀ 2).toNat = 0
  · rw [h0]; decide
  have hb : ((arg s₀ 1).setWidth 64 : Addr).toNat = (arg s₀ 1).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (arg s₀ 1).isLt (by decide))]
  have hs : ((arg s₀ 7).setWidth 64 : Addr).toNat = (arg s₀ 7).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (arg s₀ 7).isLt (by decide))]
  exact len_add_le32 he.pre.msgScr (by rw [hb]; exact he.pre.nMsg) (by rw [hs]; exact he.pre.nScr) (by decide)

end

/-! ## The environments -/

section
variable {p : Params} (hn : p.n ≤ 32) (stack : Nat)

/-- `Ctx`, as the hashes of the message see it. -/
def henv : HEnv where
  Pre := Ent p stack
  Pub := SPub p
  C := Ctx p stack
  Free := Free p stack
  S s₀ := arg s₀ 7
  E := E1
  A := arg
  ebx _ hc := hc.ebx
  esp _ hc := hc.esp
  keep h₀ hc hrd hwr hb hs hf hfr := hc.keep h₀ hn hrd hwr hs hb hf hfr
  scrW h₀ hc := sc_wr h₀ hc
  nS h₀ := h₀.nScr
  workFree {s₀ o l} h₀ h₁ h₂ := by
    have : oHs = 36864 := rfl
    have : hashLen = 256 := rfl
    exact free_off hn (freeO_high hn (by show 12640 ≤ o; omega_arith) (by omega_arith))
  sp h₀ := e1_48 h₀
  stkFree h₀ := .inr (.inl (kb48 h₀))
  stkScr h₀ := h₀.stk_sc.sub_left (kb48 h₀)
  argIn h₀ hc i hi := by have := hc.argIn h₀ hi; rwa [hc.esp] at this
  argV h₀ hc i hi := by rw [argAt_eq]; exact hc.args i hi
  pub h₀ h₀' hq := ⟨hq.args 7 (by decide), by simp only [E1, E0, hq.esp], fun i hi => hq.args i hi⟩

/-- `Ctx0`, as `midState` sees it, with `p.n = 16`. -/
def menv (h16 : p.n = 16) : MEnv where
  Pre := Ent p stack
  Pub := SPub p
  C := Ctx0 p stack
  Free := Free0 p stack
  S s₀ := arg s₀ 7
  E := E1
  ebx _ hc := hc.ebx
  esp _ hc := hc.esp
  keep h₀ hc hrd hwr hb hs hf hfr := hc.keep h₀ hn hrd hwr hs hb hf hfr
  scrW h₀ hc := by
    rw [hc.wr, h₀.pre.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  nS h₀ := h₀.nScr
  sp h₀ := e1_48 h₀
  stkFree h₀ := .inr (.inl (kb48 h₀))
  stkScr h₀ := h₀.stk_sc.sub_left (kb48 h₀)
  midFree _ := free_off0 hn (by rw [h16]; decide)
  blkFree _ := free_off0 hn (by rw [h16]; decide)
  pub h₀ h₀' hq := ⟨hq.args 7 (by decide), by simp only [E1, E0, hq.esp]⟩

end

/-! ## The hash value after `PK.seed`'s block -/

section
variable {p : Params} {stack : Nat}

theorem chunk_len (hn : p.n ≤ 32) (s₀ : State) {c : Nat} (hc : c < 4) : (chunk (SKb p s₀) p.n c).length = p.n := by
  have hsk : p.skLen = 4 * p.n := rfl
  simp only [chunk, List.length_take, List.length_drop, Proof.MlKem.bytesAt_length]
  have : p.n * c + p.n ≤ 4 * p.n := by
    have := Nat.mul_le_mul_left p.n (show c ≤ 3 by omega_arith); omega_arith
  omega_arith

/-- `midState`, from `Ctx0` to `Ctx`. -/
theorem mid_piece (h : P2 p) {f : Impl.SlhDsa.X86.Sha2.Fns}
    (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode) (hst : stackUse f.cCode = 0) :
    Piece (Ent p stack) (SPub p) (Ctx0 p stack) (Ctx p stack) (Impl.SlhDsa.X86.Sha2.midState p f) := by
  have hn := h.pf.n32
  refine ((menv hn stack h.n16).midState_piece16 h.n16 hv hsp hst (K := fun _ _ => True)
    (fun _ _ _ _ _ _ _ => trivial) (PK := fun s₀ => chunk (SKb p s₀) p.n 2)
    (fun s₀ _ => by rw [chunk_len hn s₀ (by decide), h.n16]) fun s₀ s _ hc => ?_).mono
    (fun _ _ _ h => ⟨h, trivial⟩) fun _ _ _ h' => ⟨h'.1, by rw [famOf_sha2 h.fam]; exact h'.2.2⟩
  have e := hc.keys 2 (by decide)
  rw [b256, ← h.n16]
  exact e

end

/-! ## `R` and the digest -/

theorem prfMsg_sha2 {p : Params} (hf : p.family = .sha2) (hc : p.category = 1) (K rnd M : List Byte) :
    prfMsg p K rnd M = (Spec.Hmac.hmac Spec.Hmac.sha256 K (rnd ++ M)).take p.n := by
  simp only [prfMsg, hf, hc, ite_true]

section
variable {p : Params} {stack : Nat} (h : P2 p)
include h

theorem Rv_sha2 (s₀ : State) :
    Rv p s₀ = (Spec.Hmac.hmac Spec.Hmac.sha256 (chunk (SKb p s₀) p.n 1) (rndB p s₀ ++ Mp s₀)).take p.n :=
  prfMsg_sha2 h.fam h.cat _ _ _

theorem Rv_len (s₀ : State) : (Rv p s₀).length = 16 := by
  rw [Rv_sha2 h, List.length_take, Sha2Hash.hmac_eq (by rw [chunk_len h.pf.n32 s₀ (by decide), h.n16]),
    Sha2Hash.hash_length, h.n16]; rfl

theorem Dv_sha2 (s₀ : State) :
    Dv p s₀ = (Spec.Sha256.hash (Rv p s₀ ++ chunk (SKb p s₀) p.n 2 ++
      Spec.Sha256.hash (Rv p s₀ ++ chunk (SKb p s₀) p.n 2 ++ chunk (SKb p s₀) p.n 3 ++ Mp s₀) ++
        [0, 0, 0, 0])).take p.m :=
  Sha2Hash.hMsg_eq h.fam h.cat h.m0 h.m32 _ _ _ _

/-- `addrnd`, as a piece of the message. -/
theorem rnd_ok : (henv h.pf.n32 stack).PieceOk (.mem (Impl.SlhDsa.X86.argAt 5)) 16 (fun s₀ => arg s₀ 5)
    (fun s₀ => rndB p s₀) := by
  have hn := h.pf.n32
  have : oHs = 36864 := rfl
  have : oHw = 36960 := rfl
  refine ⟨(henv hn stack).mv_arg (by decide) (by decide) (i := 5) (by decide), fun _ => rfl, by decide,
    fun s₀ s₀' _ _ hq => hq.args 5 (by decide), fun s₀ h₀ => ?_, fun s₀ h₀ => ?_, fun s₀ h₀ => ?_,
    fun s₀ h₀ => ?_, fun s₀ s h₀ hc => ?_, fun s₀ _ => by rw [Proof.MlKem.bytesAt_length, h.n16],
    fun s₀ s h₀ hc => ?_⟩
  · have := h₀.pre.nRnd; rw [h.n16] at this; exact this
  · have r := h₀.pre.rndScr; rw [h.n16] at r; exact r.sub_right (Ent.scr_sub (by decide))
  · have r := h₀.pre.rndScr; rw [h.n16] at r; exact r.sub_right (Ent.scr_sub (by decide))
  · have r := h₀.pre.kRnd; rw [h.n16] at r; exact r.sub_left (fun a ha => h₀.stk_sub a (kb48 h₀ a ha))
  · refine Covers.left (Covers.of_mem fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    show _ ∈ s.rd
    rw [hc.rd, h₀.pre.rd, h.n16]; simp
  · have r := h₀.pre
    rw [b256, ← h.n16]
    exact hc.ext h₀ r.rndScr.symm r.kRnd r.rndSig.symm (by have := r.nRnd; omega_arith)

theorem ctx_ok : (henv h.pf.n32 stack).DataOk 3 4 (fun s₀ => ctxB s₀) := by
  have : oHs = 36864 := rfl
  have : oHw = 36960 := rfl
  refine ⟨fun s₀ h₀ => h₀.pre.nCtx, fun s₀ h₀ => h₀.pre.ctxScr.sub_right (Ent.scr_sub (by decide)),
    fun s₀ h₀ => h₀.pre.ctxScr.sub_right (Ent.scr_sub (by decide)),
    fun s₀ h₀ => h₀.pre.kCtx.sub_left (fun a ha => h₀.stk_sub a (kb48 h₀ a ha)), fun s₀ s h₀ hc => ?_,
    fun s₀ _ => Proof.MlKem.bytesAt_length _ _ _, fun s₀ s h₀ hc => ?_⟩
  · refine Covers.left (Covers.of_mem fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    show (⟨(arg s₀ 3).setWidth 64, (arg s₀ 4).toNat⟩ : Region) ∈ s.rd
    rw [hc.rd, h₀.pre.rd]; simp
  · rw [b256]
    exact hc.ext h₀ h₀.pre.ctxScr.symm h₀.pre.kCtx h₀.pre.ctxSig.symm (by have := h₀.pre.nCtx; omega_arith)

theorem msg_ok : (henv h.pf.n32 stack).DataOk 1 2 (fun s₀ => msgB s₀) := by
  have : oHs = 36864 := rfl
  have : oHw = 36960 := rfl
  refine ⟨fun s₀ h₀ => h₀.pre.nMsg, fun s₀ h₀ => h₀.pre.msgScr.sub_right (Ent.scr_sub (by decide)),
    fun s₀ h₀ => h₀.pre.msgScr.sub_right (Ent.scr_sub (by decide)),
    fun s₀ h₀ => h₀.pre.kMsg.sub_left (fun a ha => h₀.stk_sub a (kb48 h₀ a ha)), fun s₀ s h₀ hc => ?_,
    fun s₀ _ => Proof.MlKem.bytesAt_length _ _ _, fun s₀ s h₀ hc => ?_⟩
  · refine Covers.left (Covers.of_mem fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    show (⟨(arg s₀ 1).setWidth 64, (arg s₀ 2).toNat⟩ : Region) ∈ s.rd
    rw [hc.rd, h₀.pre.rd]; simp
  · rw [b256]
    exact hc.ext h₀ h₀.pre.msgScr.symm h₀.pre.kMsg h₀.pre.msgSig.symm (by have := h₀.pre.nMsg; omega_arith)

theorem hdr_ok : (henv h.pf.n32 stack).PieceOk (.scr Impl.SlhDsa.X86.Shake.oHdr) 2
    (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 Impl.SlhDsa.X86.Shake.oHdr) (fun s₀ => hdrB s₀) :=
  (henv h.pf.n32 stack).pieceOk_scr (.inl (by decide)) (by decide) (fun _ _ => rfl)
    fun _ _ _ hc => by rw [b256]; exact hc.hdr

/-- A free part of `scratch` from `oKp` on. -/
theorem buf_free {s₀ : State} {o l : Nat} (h₁ : oKp ≤ o) (h₂ : o + l ≤ 65536) :
    Free p stack s₀ ⟨at' (SA s₀) o, l⟩ := by
  have : oKp = 37120 := rfl
  exact free_off h.pf.n32 (freeO_high h.pf.n32 (by show 12640 ≤ o; omega_arith) h₂)

theorem sig32_le : 32 ≤ p.sigLen := by have := h.pf.sigN; rw [h.n16] at this; omega_arith

/-- The signature's first `l ≤ 32` bytes are apart from `scratch`. -/
theorem sig_scr {s₀ : State} (h₀ : Ent p stack s₀) {l o k : Nat} (hl : l ≤ 32) (hk : o + k ≤ 65536) :
    Region.Disjoint ⟨SIGA s₀, l⟩ ⟨at' (SA s₀) o, k⟩ :=
  (h₀.sig_sc.sub_left (Region.sub_prefix (by have := sig32_le h; omega_arith))).sub_right (Ent.scr_sub hk)

/-- `R`, to the signature's first 16 bytes (and 16 more). -/
theorem hashR2_piece {f : Impl.SlhDsa.X86.Sha2.Fns} {H : Impl.Pbkdf2.Stream.X86.Hash} (hH : HashOK H)
    (hS : H.S = 96) (hWb : hH.Wb ≤ 160) (hfs : f.hs = H) (hF : H.F = 32) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x) :
    Piece (Ent p stack) (SPub p) (Ctx p stack)
      (fun s₀ s => Ctx p stack s₀ s ∧ bytesAt s.mem (SIGA s₀) p.n = Rv p s₀) (Impl.SlhDsa.X86.Sha2.hashR p f) := by
  have hn := h.pf.n32
  have : oKp = 37120 := rfl
  have : oMb = 37216 := rfl
  have hsg := sig32_le h
  refine (((henv hn stack).hashR_piece hH hS hWb h.n16 hfs hF hD hhash (K := fun _ _ => True)
    (fun _ _ _ _ _ _ _ => trivial) (fun s₀ => chunk (SKb p s₀) p.n 1)
    (fun s₀ _ => by rw [chunk_len hn s₀ (by decide), h.n16])
    (fun s₀ s _ hc => by
      have e := hc.keys 1 (by decide)
      rw [b256, ← h.n16]; exact e)
    (fun s₀ _ o l h₁ h₂ => buf_free h h₁ (by omega_arith)) (rnd_ok h) (hdr_ok h) (ctx_ok h) (msg_ok h)
    (fun s₀ h₀ => by
      have := h₀.ctx; have := msg_len h₀
      show 82 + (arg s₀ 4).toNat + (arg s₀ 2).toNat < 2 ^ 32; omega_arith) ?_
    (fun s₀ h₀ => sig_scr h h₀ (by decide) (by decide))).mono (fun _ _ _ h => ⟨h, trivial⟩) ?_)
  · refine ⟨(henv hn stack).mv_arg (by decide) (by decide) (i := 6) (by decide), fun _ => rfl,
      fun s₀ s₀' _ _ hq => hq.args 6 (by decide), fun _ _ => rfl,
      fun s₀ h₀ => by have := h₀.nSig; show (arg s₀ 6).toNat + 32 ≤ 2 ^ 32; omega_arith,
      fun s₀ h₀ => sig_scr h h₀ (by decide) (by decide), fun s₀ h₀ => sig_scr h h₀ (by decide) (by decide),
      fun s₀ h₀ => h₀.stk_sig.sub_left (kb48 h₀) |>.sub_right (Region.sub_prefix (by omega_arith)),
      fun s₀ _ => .inr (.inr (Region.sub_prefix (by omega_arith))), fun s₀ s h₀ hc => ?_⟩
    exact Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨SIG p s₀, sig_wr h₀ hc, 0, (BitVec.add_zero _).symm, by simp; omega_arith⟩
  · intro s₀ s h₀ h'
    refine ⟨h'.1, ?_⟩
    rw [Rv_sha2 h, ← bytesAt_take8 _ _ (show p.n ≤ 32 by rw [h.n16]; decide), ← b256]
    exact congrArg (List.take p.n) h'.2.2

/-- `R` and the signature's first 16 bytes, pinned. -/
def henvR (stack : Nat) : HEnv :=
  (henv h.pf.n32 stack).pin (fun s₀ => ⟨SIGA s₀, 16⟩) (fun s₀ => Rv p s₀)
    (fun s₀ h₀ => (sig_scr h h₀ (by decide) (by decide)).symm)
    (fun s₀ h₀ => h₀.stk_sig.sub_left (kb48 h₀) |>.sub_right (Region.sub_prefix (by have := sig32_le h; omega_arith)))
    (fun _ => by show (16 : Nat) ≤ 2 ^ 64; decide)

/-- The digest to `oDigest`, keeping `R`. -/
theorem hashD2_piece {f : Impl.SlhDsa.X86.Sha2.Fns} {H : Impl.Pbkdf2.Stream.X86.Hash} (hH : HashOK H)
    (hS : H.S = 96) (hWb : hH.Wb ≤ 160) (hfs : f.hs = H) (hF : H.F = 32) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x) :
    Piece (Ent p stack) (SPub p) (fun s₀ s => Ctx p stack s₀ s ∧ bytesAt s.mem (SIGA s₀) p.n = Rv p s₀)
      (HD p stack) (Impl.SlhDsa.X86.Sha2.hashD p f Impl.SlhDsa.X86.Shake.aSig) := by
  have hn := h.pf.n32
  have : oKp = 37120 := rfl
  have : oMb = 37216 := rfl
  have : Layout.oDigest = 30304 := rfl
  have hsg := sig32_le h
  let E := henvR h stack
  have hr : E.PieceOk (.mem (Impl.SlhDsa.X86.argAt 6)) 16 (fun s₀ => arg s₀ 6) (fun s₀ => Rv p s₀) := by
    refine ⟨E.mv_arg (by decide) (by decide) (i := 6) (by decide), fun _ => rfl, by decide,
      fun s₀ s₀' _ _ hq => hq.args 6 (by decide), fun s₀ h₀ => by have := h₀.nSig; omega_arith,
      fun s₀ h₀ => sig_scr h h₀ (by decide) (by decide), fun s₀ h₀ => sig_scr h h₀ (by decide) (by decide),
      fun s₀ h₀ => h₀.stk_sig.sub_left (kb48 h₀) |>.sub_right (Region.sub_prefix (by omega_arith)),
      fun s₀ s h₀ hc => ?_, fun s₀ _ => Rv_len h s₀, fun s₀ s _ hc => hc.2⟩
    exact Covers.right (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨SIG p s₀, sig_wr h₀ hc.1, 0, by simp, by simp; omega_arith⟩)
  refine ((E.hashD_piece hH hS hWb h.n16 hfs hF hD hhash (K := fun _ _ => True)
    (fun _ _ _ _ _ _ _ => trivial) (i := 6) (by decide)
    (Seed := fun s₀ => chunk (SKb p s₀) p.n 2) (Root := fun s₀ => chunk (SKb p s₀) p.n 3) hr rfl
    (fun s₀ h₀ => (sig_scr h h₀ (by decide) (by decide)))
    (fun s₀ _ => by rw [chunk_len hn s₀ (by decide), h.n16]) (fun s₀ _ => by rw [chunk_len hn s₀ (by decide), h.n16])
    (fun s₀ s _ hc => by have e := hc.1.keys 2 (by decide); rw [b256, ← h.n16]; exact e)
    (fun s₀ s _ hc => by have e := hc.1.keys 3 (by decide); rw [b256, ← h.n16]; exact e)
    (Sha2Hash.HEnv.PieceOk.pin _ (hdr_ok h)) (Sha2Hash.HEnv.DataOk.pin _ (ctx_ok h))
    (Sha2Hash.HEnv.DataOk.pin _ (msg_ok h))
    (fun s₀ h₀ => by
      have := h₀.ctx; have := msg_len h₀
      show 50 + (arg s₀ 4).toNat + (arg s₀ 2).toNat < 2 ^ 32; omega_arith)
    (fun s₀ h₀ o l h₁ h₂ => ⟨buf_free h h₁ (by omega_arith), (sig_scr h h₀ (by decide) (by omega_arith)).symm⟩)
    (fun s₀ h₀ => ⟨free_off hn (freeO_high hn (by decide) (by decide)),
      (sig_scr h h₀ (by decide) (by decide)).symm⟩)).mono
    (fun s₀ s _ h' => ⟨⟨h'.1, by rw [b256, ← h.n16]; exact h'.2⟩, trivial⟩) ?_)
  intro s₀ s _ h'
  obtain ⟨⟨hc, hR⟩, -, hd⟩ := h'
  refine ⟨hc, by rw [h.n16, ← b256]; exact hR, ?_⟩
  rw [Dv_sha2 h, ← bytesAt_take8 _ _ h.m32, ← b256]
  exact congrArg (List.take p.m) hd

end

/-! ## The body -/

/-- What the proofs of SHA2's `sign` need of the parameter set and the callees. -/
structure Hyp2 (p : Params) (f : Impl.SlhDsa.X86.Sha2.Fns) (H : Impl.Pbkdf2.Stream.X86.Hash) (hH : HashOK H)
    (stkF stkX : Nat) : Prop where
  p2 : P2 p
  tt : TT p
  nb : NB p
  vF : Verified X86.target (Impl.SlhDsa.X86.Shake.forsCode p f.toFns) (forsContract p stkF)
  spF : NoSp (Impl.SlhDsa.X86.Shake.forsCode p f.toFns)
  suF : stackUse (Impl.SlhDsa.X86.Shake.forsCode p f.toFns) ≤ stkF
  vX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f.toFns) (xmssContract p stkX)
  spX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f.toFns)
  suX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f.toFns) ≤ stkX
  vC : Verified X86.target f.cCode Proof.Sha256.compressX86
  spC : NoSp f.cCode
  stC : stackUse f.cCode = 0
  hs : f.hs = H
  hS : H.S = 96
  hWb : hH.Wb ≤ 160
  hF : H.F = 32
  hD : H.D = 32
  hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x
  spI : NoSp H.initC
  spU : NoSp H.updC
  spFin : NoSp H.finC
  fpF : noFp (Impl.SlhDsa.X86.Shake.forsCode p f.toFns) = true
  fpX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f.toFns) = true
  fpC : noFp f.cCode = true
  fpI : noFp H.initC = true
  fpU : noFp H.updC = true
  fpFin : noFp H.finC = true

section
variable {p : Params} {f : Impl.SlhDsa.X86.Sha2.Fns} {H : Impl.Pbkdf2.Stream.X86.Hash} {hH : HashOK H}
  {stkF stkX stack : Nat}

/-- The body, for `ctx_len < 256`. -/
theorem body2_piece (Y : Hyp2 p f H hH stkF stkX) (hF : stkF + 28 ≤ stack) (hX : stkX + 28 ≤ stack) :
    Piece (Ent p stack) (SPub p) (fun s₀ s => Only [.eax] (P0 s₀) s)
      (fun s₀ s => LeafEnd s₀ (WB p stack s₀) s ∧ TopB p s₀ s) (Impl.SlhDsa.X86.FnSha2.signBody p f) :=
  (Piece.seq (pro_piece Y.p2.pf) (Piece.seq (mid_piece Y.p2 Y.vC Y.spC Y.stC)
    (Piece.seq (hashR2_piece Y.p2 hH Y.hS Y.hWb Y.hs Y.hF Y.hD Y.hhash)
    (Piece.seq (hashD2_piece Y.p2 hH Y.hS Y.hWb Y.hs Y.hF Y.hD Y.hhash)
      (signTail_piece Y.p2.pf Y.tt Y.vF Y.spF Y.suF hF Y.vX Y.spX Y.suX hX))))).mono (fun _ _ _ h => h)
    fun _ _ he h => tail_top Y.p2.pf he h

end

/-! ## Code that never writes `esp` -/

section
variable {p : Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86.Sha2.Fns} (hI : NoSp f.hs.initC)
  (hU : NoSp f.hs.updC) (hF : NoSp f.hs.finC)
include h16 hI hU hF

theorem hashR_nosp2 : NoSp (Impl.SlhDsa.X86.Sha2.hashR p f) := by
  unfold Impl.SlhDsa.X86.Sha2.hashR Impl.SlhDsa.X86.Sha2.hashM Impl.SlhDsa.X86.Sha2.padKey
    Impl.SlhDsa.X86.Sha2.sInit Impl.SlhDsa.X86.Sha2.sUpd Impl.SlhDsa.X86.Sha2.sFin
  simp only [h16, Impl.SlhDsa.X86.Sha2.sPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat (first | apply NoSp.seq | exact NoSp.callWith hU | exact NoSp.callWith hF | exact NoSp.callWith hI |
    exact nospL (by decide))

theorem hashD_nosp2 : NoSp (Impl.SlhDsa.X86.Sha2.hashD p f Impl.SlhDsa.X86.Shake.aSig) := by
  unfold Impl.SlhDsa.X86.Sha2.hashD Impl.SlhDsa.X86.Sha2.hashM Impl.SlhDsa.X86.Sha2.mgfPrep
    Impl.SlhDsa.X86.Sha2.sInit Impl.SlhDsa.X86.Sha2.sUpd Impl.SlhDsa.X86.Sha2.sFin
  simp only [h16, Impl.SlhDsa.X86.Sha2.sPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat (first | apply NoSp.seq | exact NoSp.callWith hU | exact NoSp.callWith hF | exact NoSp.callWith hI |
    exact nospL (by decide))

end

section
variable {p : Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86.Sha2.Fns} (hI : noFp f.hs.initC = true)
  (hU : noFp f.hs.updC = true) (hF : noFp f.hs.finC = true)
include h16 hI hU hF

theorem hashR_fp2 : noFp (Impl.SlhDsa.X86.Sha2.hashR p f) = true := by
  unfold Impl.SlhDsa.X86.Sha2.hashR Impl.SlhDsa.X86.Sha2.hashM Impl.SlhDsa.X86.Sha2.padKey
    Impl.SlhDsa.X86.Sha2.sInit Impl.SlhDsa.X86.Sha2.sUpd Impl.SlhDsa.X86.Sha2.sFin
  simp only [h16, Impl.SlhDsa.X86.Sha2.sPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat (first | apply noFp_seq | exact Fp.callWith hU | exact Fp.callWith hF | exact Fp.callWith hI |
    exact fpL (by decide))

theorem hashD_fp2 : noFp (Impl.SlhDsa.X86.Sha2.hashD p f Impl.SlhDsa.X86.Shake.aSig) = true := by
  unfold Impl.SlhDsa.X86.Sha2.hashD Impl.SlhDsa.X86.Sha2.hashM Impl.SlhDsa.X86.Sha2.mgfPrep
    Impl.SlhDsa.X86.Sha2.sInit Impl.SlhDsa.X86.Sha2.sUpd Impl.SlhDsa.X86.Sha2.sFin
  simp only [h16, Impl.SlhDsa.X86.Sha2.sPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat (first | apply noFp_seq | exact Fp.callWith hU | exact Fp.callWith hF | exact Fp.callWith hI |
    exact fpL (by decide))

end

section
variable {p : Params} {f : Impl.SlhDsa.X86.Sha2.Fns} {H : Impl.Pbkdf2.Stream.X86.Hash} {hH : HashOK H}
  {stkF stkX : Nat}

theorem Hyp2.spI' (Y : Hyp2 p f H hH stkF stkX) : NoSp f.hs.initC := by rw [Y.hs]; exact Y.spI
theorem Hyp2.spU' (Y : Hyp2 p f H hH stkF stkX) : NoSp f.hs.updC := by rw [Y.hs]; exact Y.spU
theorem Hyp2.spFin' (Y : Hyp2 p f H hH stkF stkX) : NoSp f.hs.finC := by rw [Y.hs]; exact Y.spFin

theorem body2_nosp (Y : Hyp2 p f H hH stkF stkX) : NoSp (Impl.SlhDsa.X86.FnSha2.signBody p f) :=
  NoSp.seq Y.nb.pro (NoSp.seq (Sha2Mid.midState_nosp Y.p2.n16 Y.spC)
    (NoSp.seq (hashR_nosp2 Y.p2.n16 Y.spI' Y.spU' Y.spFin') (NoSp.seq (hashD_nosp2 Y.p2.n16 Y.spI' Y.spU' Y.spFin')
      (signTail_nosp Y.nb Y.spF Y.spX))))

theorem sign2_nosp (Y : Hyp2 p f H hH stkF stkX) : NoSp (Impl.SlhDsa.X86.FnSha2.signCode p f) :=
  NoSp.leaf (NoSp.seq (nospL (by decide)) (NoSp.ite (body2_nosp Y) (nospL (by decide))))

theorem Hyp2.fpI' (Y : Hyp2 p f H hH stkF stkX) : noFp f.hs.initC = true := by rw [Y.hs]; exact Y.fpI
theorem Hyp2.fpU' (Y : Hyp2 p f H hH stkF stkX) : noFp f.hs.updC = true := by rw [Y.hs]; exact Y.fpU
theorem Hyp2.fpFin' (Y : Hyp2 p f H hH stkF stkX) : noFp f.hs.finC = true := by rw [Y.hs]; exact Y.fpFin

theorem body2_fp (Y : Hyp2 p f H hH stkF stkX) : noFp (Impl.SlhDsa.X86.FnSha2.signBody p f) = true :=
  noFp_seq Y.nb.fpPro (noFp_seq (Sha2Mid.midState_fp Y.p2.n16 Y.fpC)
    (noFp_seq (hashR_fp2 Y.p2.n16 Y.fpI' Y.fpU' Y.fpFin') (noFp_seq (hashD_fp2 Y.p2.n16 Y.fpI' Y.fpU' Y.fpFin')
      (signTail_fp Y.nb Y.fpF Y.fpX))))

/-- SHA2's `sign` meets `signContract` with `stack` bytes, for a `stack` the
precondition can hold with. -/
theorem sign2_verified_of {stack : Nat} (Y : Hyp2 p f H hH stkF stkX) (hF : stkF + 28 ≤ stack)
    (hX : stkX + 28 ≤ stack) (h64 : 64 ≤ stack) (hs : stack ≤ 2 ^ 16)
    (hsat : ∃ s, (signContract p X86.abi stack).pre s) :
    Verified X86.target (Impl.SlhDsa.X86.FnSha2.signCode p f) (signContract p X86.abi stack) :=
  signWith_verified (signWith_piece (body2_piece Y hF hX) (body2_nosp Y) (body2_fp Y)) h64 hs hsat

end

end VG.Proof.SlhDsa.X86.Sign
