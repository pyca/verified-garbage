module

public import VerifiedGarbage.Impl.AesGcm.X86_64.DirectGather
public import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.Call
public import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyCT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.FrontFast
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.AesGcm.X86_64.DirectGather
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-! The prepared gather path calls the same out-of-place fused block kernel as split sealing. -/

@[expose] public section
namespace VG.Proof.AesGcm.X86_64.DirectGather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64.DirectGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

structure FirstArgs (SP P D S : Addr) (n sl : Nat) (s : State) : Prop where
  desc : s.mem.readW (SP + BitVec.ofNat 64 8) 64 = P
  dst : s.mem.readW (SP + BitVec.ofNat 64 24) 64 = D
  len : s.mem.readW (SP + BitVec.ofNat 64 32) 64 = BitVec.ofNat 64 n
  src : s.mem.readW P 64 = S
  size : s.mem.readW (P + BitVec.ofNat 64 8) 64 = BitVec.ofNat 64 sl
  descR : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 8) 8
  dstR : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 24) 8
  lenR : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 32) 8
  srcR : InRegions (s.rd ++ s.wr) P 8
  sizeR : InRegions (s.rd ++ s.wr) (P + BitVec.ofNat 64 8) 8

def firstMem (m : Mem) (W S D : Addr) (n : Nat) : Mem :=
  ((m.writeW (W + BitVec.ofNat 64 224) S).writeW (W + BitVec.ofNat 64 200) D).writeW
    (W + BitVec.ofNat 64 192) (BitVec.ofNat 64 n)

structure Prepared (Ctx W SP D S : Addr) (n sl : Nat) (s t : State) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP t
  count : t.gpr .rax = BitVec.ofNat 64 (sl / 16)
  zero : t.zf = some (decide (sl / 16 = 0))
  mem : t.mem = firstMem s.mem W S D n
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem firstArgs_wp {Ctx W SP P D S : Addr} {n sl : Nat} {s : State}
    (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (h : FirstArgs SP P D S n sl s)
    (hsl : sl < 2 ^ 64) : WP isa (.block firstArgs) s (Prepared Ctx W SP D S n sl s) := by
  obtain ⟨dp, dd, dn, ds, dl, rp, rd, rn, rs, rl⟩ := h
  have w₁ := he.perm.wW (show 224 + 8 ≤ 2560 by decide)
  have w₂ := he.perm.wW (show 200 + 8 ≤ 2560 by decide)
  have w₃ := he.perm.wW (show 192 + 8 ≤ 2560 by decide)
  have h4 := shr4 sl hsl
  have hz := and_self_beq (show sl / 16 < 2 ^ 64 by omega)
  unfold firstArgs store
  apply WP.of_runBlock
  refine ⟨_, by xrun [BitVec.add_zero, he.rsp, he.r15, dp, dd, dn, ds, dl, rp, rd, rn, rs, rl, w₁, w₂, w₃, h4], ?_⟩
  constructor
  · apply he.keep
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [gpr_setReg, gpr_setFlags]
    all_goals rfl
  · simp [gpr_setReg]
  · simp only [zf_arithFlags, hz]
  all_goals rfl

/-- A reference state for the block call after the three workspace slots are set. -/
def callState (s : State) (W S D : Addr) (n : Nat) : State :=
  {s with mem := firstMem s.mem W S D n}

theorem firstMem_frame (m : Mem) (W S D : Addr) (n : Nat) :
    Frame [⟨W, 2560⟩] m (firstMem m W S D n) := by
  have slot (d : Nat) (hd : d + 8 ≤ 2560) : (⟨W, 2560⟩ : Region).Contains (W + BitVec.ofNat 64 d) 8 :=
    Offset.contains_base _ hd (by omega)
  exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) S (slot 224 (by decide))).writeW
    (List.mem_singleton_self _) D (slot 200 (by decide))).writeW (List.mem_singleton_self _)
    (BitVec.ofNat 64 n) (slot 192 (by decide))

theorem firstMem_slots (m : Mem) (W S D : Addr) (n : Nat) :
    (firstMem m W S D n).readW (W + 224#64) 64 = S ∧
    (firstMem m W S D n).readW (W + 200#64) 64 = D ∧
    (firstMem m W S D n).readW (W + 192#64) 64 = BitVec.ofNat 64 n ∧
    (firstMem m W S D n).readW (W + 176#64) 64 = m.readW (W + 176#64) 64 := by
  have sep (a b : Nat) (h : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a + 8 ≤ 2560) (hb : b + 8 ≤ 2560) :
      Mem.Sep (W + BitVec.ofNat 64 a) (64 / 8) (W + BitVec.ofNat 64 b) (64 / 8) :=
    Offset.sep W h (by omega) (by omega)
  unfold firstMem
  refine ⟨?_, ?_, Mem.readW_writeW_self64 .., ?_⟩
  · rw [Mem.readW_writeW_sep (sep 224 192 (by decide) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_sep (sep 224 200 (by decide) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_self64]
  · rw [Mem.readW_writeW_sep (sep 200 192 (by decide) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_self64]
  · rw [Mem.readW_writeW_sep (sep 176 192 (by decide) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_sep (sep 176 200 (by decide) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_sep (sep 176 224 (by decide) (by decide) (by decide)) (by decide)]

theorem firstBlocks_wp {M : CtxMode} (T : BlocksTo.SealFn M) {Ctx W SP P D S : Addr} {R n sl : Nat} {s : State}
    (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (h : FirstArgs SP P D S n sl s)
    (c : Split.CallInputs M Ctx W SP D S R n sl (callState s W S D n)) :
    WP isa (firstBlocks T.fn) s (Split.Mid2 Ctx W SP D S R sl (callState s W S D n)) := by
  have hs : sl < 2 ^ 64 := Nat.lt_of_le_of_lt c.sl_le c.data.ok.lt
  unfold firstBlocks
  refine WP.seq (WP.mono (firstArgs_wp he h hs) fun t a => ?_)
  refine WP.ite (decide (sl / 16 = 0)) (by simp only [eval, a.zero]) (fun hz => ?_) (fun _ => ?_)
  · exact WP.block_nil (Split.mid2_zero ⟨a.env, a.count, a.zero, a.mem, a.rd, a.wr⟩ (of_decide_eq_true hz))
  · exact Split.Compact.call_ok c T a.env a.count a.mem a.rd a.wr

open VG.Impl.AesGcm.X86_64 (at_)

theorem loadDesc_wp {s : State} (hr : InRegions (s.rd ++ s.wr) (s.gpr .rsp + 8#64) 8) :
    WP isa (.block [.mov .r10 (.mem (at_ .rsp 8))]) s (Gather.LdF .r10 .rsp 8 s) := by
  refine WP.of_runBlock ⟨_, by xrun [hr], ?_, ?_, ?_, ?_, ?_⟩
  · simp [gpr_setReg]
  · intro r hr; simp [gpr_setReg, hr]
  all_goals rfl

theorem desc_check : ∃ hc, (taint.check (Taint.ofRegs [.rsp]) (.block [.mov .r10 (.mem (at_ .rsp 8))]) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem rest_check : ∃ hc, (taint.check (Taint.ofRegs [.r10, .rsp, .r15]) (.block firstArgs.tail) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem firstArgs_rel {Ctx W SP P D S : Addr} {n sl : Nat} {s t : State}
    (es : Env Ctx (W + 16#64) W SP s) (et : Env Ctx (W + 16#64) W SP t)
    (a : FirstArgs SP P D S n sl s) (b : FirstArgs SP P D S n sl t) :
    RelCT isa (fun x y => x = s ∧ y = t) (.block firstArgs) fun _ _ => True := by
  have agree : ∀ x y : State, x = s ∧ y = t → ∀ r ∈ [Reg.rsp, .r15], x.gpr r = y.gpr r := by
    rintro _ _ ⟨rfl, rfl⟩ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [es.rsp, et.rsp]
    · rw [es.r15, et.r15]
  refine Gather.rel_ld (l := firstArgs.tail) (Gather.LdF .r10 .rsp 8) ?_ ?_ ?_
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨loadDesc_wp (es.rsp ▸ a.descR), loadDesc_wp (et.rsp ▸ b.descR)⟩
  · exact rel_taint [.rsp] (fun x y h r hr => agree x y h r (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using (Or.inl (List.mem_singleton.mp hr) : r = .rsp ∨ r = .r15))) desc_check
  · refine rel_taint [.r10, .rsp, .r15] (Gather.ld_agree agree ?_) rest_check
    rintro _ _ ⟨rfl, rfl⟩
    rw [es.rsp, et.rsp, a.desc, b.desc]

theorem firstBlocks_rel {M : CtxMode} (T : BlocksTo.SealFn M) {Ctx W SP P D S : Addr} {R n sl : Nat} {s t : State}
    (es : Env Ctx (W + 16#64) W SP s) (et : Env Ctx (W + 16#64) W SP t)
    (a : FirstArgs SP P D S n sl s) (b : FirstArgs SP P D S n sl t)
    (c : Split.CallInputs M Ctx W SP D S R n sl (callState s W S D n))
    (c' : Split.CallInputs M Ctx W SP D S R n sl (callState t W S D n)) :
    RelCT isa (fun x y => x = s ∧ y = t) (firstBlocks T.fn) fun _ _ => True := by
  have hs : sl < 2 ^ 64 := Nat.lt_of_le_of_lt c.sl_le c.data.ok.lt
  unfold firstBlocks
  refine RelCT.seq ((firstArgs_rel es et a b).wp (F₁ := Prepared Ctx W SP D S n sl s) (F₂ := Prepared Ctx W SP D S n sl t) (fun _ _ h => ?_)) ?_
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨firstArgs_wp es a hs, firstArgs_wp et b hs⟩
  · refine RelCT.ite (fun _ _ h => by simp only [eval, h.2.1.zero, h.2.2.zero]) ?_ ?_
    · exact StreamTo.skip_rel fun _ _ _ => trivial
    · exact (Split.Compact.callPart_rel c c' T).mono (fun _ _ h =>
        ⟨⟨h.1.2.1.env, h.1.2.1.count, h.1.2.1.mem, h.1.2.1.rd, h.1.2.1.wr⟩,
         ⟨h.1.2.2.env, h.1.2.2.count, h.1.2.2.mem, h.1.2.2.rd, h.1.2.2.wr⟩⟩) fun _ _ _ => trivial

end VG.Proof.AesGcm.X86_64.DirectGather

end

/-! Bind the gather ABI to the shared one-shot entry with the destination at stack argument two. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Impl.AesGcm.X86_64 (oneEntry)

abbrev Layout (M : CtxMode) (s : State) := GatherLayout M s 2560 56

namespace Layout
variable {M : CtxMode} {s : State} (h : Layout M s)
include h

theorem oneCtx (hc : 256 ≤ M.len) :
    OneCtx s 6 (K s) (W s) (SP s) (Nn s) (Ad s) (Dst s) (NL s) (AL s).toNat (L s) := by
  have k : Region.Sub (below (SP s) 24) (below (SP s) 56) := below_sub (by decide) (by decide)
  have ar : stackArgAddr s 0 = SP s + 8#64 := by simp [stackArgAddr, SP]
  apply OneCtx.ofAt (cl := M.len) (w := 5) (id := 2) (il := 3) _ hc
  · rw [h.rd]; exact covers_of_mem (r := kR M s) (by simp)
  · rw [h.rd]; exact covers_of_mem (r := nR s) (by simp)
  · rw [h.rd]; exact covers_of_mem (r := aR s) (by simp)
  · rw [h.rd]; exact covers_of_mem (r := argR s) (by simp)
  · rw [h.wr]; exact covers_of_mem (r := dR s) (by simp)
  · rw [h.wr]; exact covers_of_mem (r := ⟨W s, 2560⟩) (by simp)
  · unfold Proof.AesGcm.oneLay Proof.AesGcm.args
    rw [ar]
    exact ⟨h.k_d, h.k_w, h.n_d, h.n_w, h.a_d, h.a_w, h.d_w, h.d_a, h.w_a, h.r_d, h.r_w,
      h.b_k.sub_left k, h.b_n.sub_left k, h.b_a.sub_left k, h.b_d.sub_left k, h.b_w.sub_left k,
      h.w_k, h.w_n, h.w_ad, h.w_d, h.w_w, Nat.le_trans (by decide) h.w_sp, h.w_sp', h.rounds⟩

theorem ext : CtxExt M (K s) (W s + 16#64) (W s) (SP s) (Dst s) (L s) s := by
  refine ⟨h.w_k, h.k_w.sub_right (Lay.wSub (by decide)), h.k_w, h.k_d,
    h.b_k.sub_left (below_sub (by decide) (by decide)), ?_, h.ok⟩
  rw [h.rd]; exact covers_of_mem (r := kR M s) (by simp)

theorem front (hc : 256 ≤ M.len) : FrontRead s := by
  refine ⟨(h.oneCtx hc).args, fun hn => ?_, fun hn => ?_, ?_⟩
  · rw [h.rd]
    exact ⟨dsR s, by simp, Offset.contains_base _ (by omega) (by have := h.w_ds; omega)⟩
  · simp [fl_eq, hn, sl]
  · exact h.glen ▸ gl_mono s (k0_le s)

/-- Stack arguments are preserved by nonce initialization and AAD absorption. -/
theorem stack_word {t : State}
    (fr : Frame [⟨W s, 2560⟩, below (SP s) 8] s.mem t.mem)
    (i : Nat) (hi : i < 6) :
    t.mem.readW (SP s + BitVec.ofNat 64 (8 * (i + 1))) 64 = stackArg s i := by
  have sub : Region.Sub ⟨SP s + BitVec.ofNat 64 (8 * (i + 1)), 8⟩ (argR s) := by
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, ← add_ofNat_assoc]
    exact Offset.sub_base _ (by omega)
  exact fr.readW (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.w_a.symm.sub_left sub
    · exact Offset.disjoint_below _ (by omega)) (by decide)

/-- Reading the first descriptor after the AAD phase observes its original source and length. -/
theorem first_args {t : State} (nz : 0 < Cnt s)
    (fr : Frame [⟨W s, 2560⟩, below (SP s) 8] s.mem t.mem) (rd : t.rd = s.rd) (wr : t.wr = s.wr) :
    FirstArgs (SP s) (Src s) (Dst s) (sb s 0) (L s) (sl s 0) t := by
  have a := (h.oneCtx M.ge).args
  have covers : Covers [dsR s] (s.rd ++ s.wr) := by rw [h.rd]; exact covers_of_mem (by simp)
  have wd := h.w_ds
  have apart : ∀ r ∈ [(⟨W s, 2560⟩ : Region), below (SP s) 8], (dsR s).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.ds_w
    · exact (h.b_ds.sub_left (below_sub (by decide) (by decide))).symm
  have f₀ : (dsR s).Contains (Src s) 8 := by simpa using (Offset.contains_base (Src s) (k := Cnt s * 16) (d := 0) (n := 8) (by omega) (by decide))
  have f₁ : (dsR s).Contains (Src s + 8#64) 8 := Offset.contains_base _ (d := 8) (by omega) (by omega)
  refine ⟨h.stack_word fr 0 (by decide), h.stack_word fr 2 (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [L, ofNat_toNat] using h.stack_word fr 3 (by decide)
  · rw [fr.readW f₀ apart (by decide)]; simp [sb]
  · rw [fr.readW f₁ apart (by decide)]; simp [sl]
  all_goals rw [rd, wr]
  · exact a 0 (by decide)
  · exact a 2 (by decide)
  · exact a 3 (by decide)
  · exact covers _ _ ⟨_, List.mem_singleton_self _, f₀⟩
  · exact covers _ _ ⟨_, List.mem_singleton_self _, f₁⟩

/-- The first source slice, after the AAD phase and the three public slot writes, meets
the out-of-place block-call contract. -/
theorem inputs {t : State} {H : Spec.Gcm.Block} {iv aad : List Byte} {mE : Mem}
    (m : OneMid s (K s) (W s) (SP s) (Dst s) (L s) H iv aad mE t) (nz : 0 < Cnt s) :
    Split.CallInputs M (K s) (W s) (SP s) (Dst s) (sb s 0) (s.gpr .rsi).toNat (L s) (sl s 0)
      (callState t (W s) (sb s 0) (Dst s) (L s)) := by
  have c := h.oneCtx M.ge
  have k : Region.Sub (below (SP s) 56) (below (SP s) 56) := below_sub (by decide) (by decide)
  have region := slice_mem s (i := 0) nz
  obtain ⟨sd, -, sw⟩ := h.ls _ region
  have f := firstMem_frame t.mem (W s) (sb s 0) (Dst s) (L s)
  obtain ⟨hs, hd, _, hr⟩ := firstMem_slots t.mem (W s) (sb s 0) (Dst s) (L s)
  have ext₁ : CtxExt M (K s) (W s + 16#64) (W s) (SP s) (Dst s) (L s) t :=
    h.ext.keep m.rd m.wr m.frame (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h.k_w
      · exact (h.b_k.sub_left (below_sub (by decide) (by decide))).symm)
  refine ⟨m.env.keep (fun _ _ => rfl) rfl rfl, c.lay, ⟨hr.trans m.rounds.1, m.rounds.2⟩,
    hd, hs, c.data.of_eq m.rd m.wr, ?_, sw, sd, h.w_ls _ region, ?_,
    h.b_w.sub_left k, h.b_d.sub_left k, (h.b_ls _ region).sub_left k, h.b_k.sub_left k,
    Nat.le_trans (by decide) h.w_sp, ext₁.keep rfl rfl f ?_⟩
  · change Covers [_] (t.rd ++ t.wr)
    rw [m.rd, m.wr, h.rd]; exact covers_of_mem (by simp [region])
  · have bound := h.glen ▸ gl_mono s (i := 1) nz
    simpa only [gl_succ, gl_zero, Nat.zero_add] using bound
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r; exact h.k_w

end Layout

namespace Layout
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxH)

variable {th : Nat} {s : State} (h : Layout (CtxMode.flaggedT th) s)
include h

theorem preparedExt (ht : 16 ≤ th) :
    CtxExt CtxMode.prepared16 (K s) (W s+16#64) (W s) (SP s) (Dst s) (L s) s := by
  have e := h.ext
  have sub : (⟨K s, 1024⟩ : Region).Sub (kR (CtxMode.flaggedT th) s) := Region.sub_prefix (show 1024 ≤ 1032 by decide)
  refine ⟨?_, e.cs.sub_left sub, e.cw.sub_left sub, e.cd.sub_left sub, e.ct.sub_right sub,
    Split.covers_pre e.cov (show 1024 ≤ 1032 by decide), e.ok.2.2.1 (Nat.le_trans ht e.ok.1)⟩
  have w : (K s).toNat + 1032 ≤ 2^64 := e.w
  change (K s).toNat + 1024 ≤ 2^64
  omega

abbrev Initial (s : State) := OneEntry s (K s) (W s) (SP s) (Ad s) (Dst s) (L s)
abbrev AadDone (s u : State) := OneMid s (K s) (W s) (SP s) (Dst s) (L s) (ctxH s.mem (K s))
  (bytesAt s.mem (Nn s) 12) (bytesAt s.mem (Ad s) (AL s).toNat) u.mem

theorem aad_wp (hf : Short.ShortFacts) (ht : 16 ≤ th) {u : State} (e : Initial s u)
    (hn : NL s = 12) (ha : (AL s).toNat ≤ 16) :
    WP isa VG.Impl.AesGcm.X86_64.Fast.aad u (AadDone s u) := by
  exact Fast.aad_mid hf (hn ▸ h.oneCtx (CtxMode.flaggedT th).ge) (h.preparedExt ht) e rfl hn rfl ha

abbrev WholeDone (s u m : State) (v : State) :=
  AadDone s u m ∧ Split.Mid2 (K s) (W s) (SP s) (Dst s) (sb s 0) (s.gpr .rsi).toNat (sl s 0)
    (callState m (W s) (sb s 0) (Dst s) (L s)) v

theorem aad_blocks_wp (hf : Short.ShortFacts) (T : BlocksTo.SealFn (CtxMode.flaggedT th)) (ht : 16 ≤ th)
    {u : State} (e : Initial s u) (g : frontGo false s = true) :
    WP isa (.seq VG.Impl.AesGcm.X86_64.Fast.aad (VG.Impl.AesGcm.X86_64.DirectGather.firstBlocks T.fn)) u
      fun v => ∃ m, WholeDone s u m v := by
  obtain ⟨nonce, count, aad, _⟩ := front_limits (h.front (CtxMode.flaggedT th).ge) g
  have hn : NL s = 12 := by simp [NL, nonce]
  have nz : 0 < Cnt s := by omega
  refine WP.seq (WP.mono (h.aad_wp hf ht e hn aad) fun m mid => ?_)
  exact WP.mono (firstBlocks_wp T mid.env (h.first_args nz mid.frame mid.rd mid.wr) (h.inputs mid nz))
    fun v blocks => ⟨m, mid, blocks⟩

end Layout
end VG.Proof.AesGcm.X86_64.DirectGather

end

/-! The ciphertext, tag and saved caller state shared by the direct gather paths. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (gctr fullTag)

abbrev changed (s : State) : List Region := [⟨W s, 2560⟩, dR s, below (SP s) 56]

structure BodyDone (_M : CtxMode) (s t : State) : Prop where
  env : Env (K s) (W s + 16#64) (W s) (SP s) t
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  saved : SavedAt t.mem (W s) s
  frame : Frame (changed s) s.mem t.mem
  cipher : bytesAt t.mem (Dst s) (L s) = gctr (ciph s) (icb s) (pt s (Cnt s))
  tag : bytesAt t.mem (W s) 16 =
    fullTag (ciph s) (hk s) (iv s) (ad s) (bytesAt t.mem (Dst s) (L s))

end VG.Proof.AesGcm.X86_64.DirectGather
