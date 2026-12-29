module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.AesGcm.Arm.Contiguous
public import VerifiedGarbage.Proof.AesGcm.Arm.Args
public import VerifiedGarbage.Proof.AesGcm.Arm.CTCrypt
public import VerifiedGarbage.Proof.AesGcm.Arm.CTOpen
public import VerifiedGarbage.Proof.AesGcm.Arm.CryptOk
public import VerifiedGarbage.Proof.AesGcm.Arm.DirectGather.Verified
public import VerifiedGarbage.Proof.AesGcm.Arm.Scrub
public import VerifiedGarbage.Proof.AesGcm.SealBuffers
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Spec.Gcm.Contiguous
import VerifiedGarbage.Proof.AesGcm.Arm.Gather.LoopCT
import VerifiedGarbage.Proof.AesGcm.Arm.Run
import VerifiedGarbage.Proof.AesGcm.Arm.StreamFinish
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Gcm.Arm.Lit
meta import VerifiedGarbage.Impl.AesGcm.Arm.Contiguous
meta import VerifiedGarbage.Proof.AesGcm.Arm.Run
meta import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Gcm.Arm.Lit

/-! The contiguous payload takes both pointers from the same fixed stack layout. -/

@[expose] public section
namespace VG.Proof.AesGcm.Arm.Contiguous

open VG VG.Arm VG.Arm.RegUpd VG.Impl.AesGcm.Arm
open VG.Impl.AesGcm.Arm.Contiguous (cryptArgs)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt)

theorem cryptArgs_run {b s : State} (argsKept : ArgsKeep 7 b s)
    (fit : b.sp.toNat + 4 * 7 ≤ 2 ^ 32) (readable : args b 7 ∈ b.rd) :
    ∃ t, runBlock isa cryptArgs s = some t ∧
      t.gpr .r4 = arg b 5 ∧ t.gpr .r5 = arg b 3 ∧ t.gpr .r6 = arg b 2 ∧
      (∀ r, r ≠ .r4 → r ≠ .r5 → r ≠ .r6 → t.gpr r = s.gpr r) ∧ Keeps s t := by
  obtain ⟨a5, v5⟩ := argsKept.at fit readable 5 (by decide) (show 4 * 5 = 20 from rfl)
  obtain ⟨a3, v3⟩ := argsKept.at fit readable 3 (by decide) (show 4 * 3 = 12 from rfl)
  obtain ⟨a2, v2⟩ := argsKept.at fit readable 2 (by decide) (show 4 * 2 = 8 from rfl)
  refine ⟨_, by simp only [cryptArgs]; arun [a5, v5, a3, v3, a2, v2], ?_, ?_, ?_, ?_, ?_⟩
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · intro r x y z; simp [gpr_setReg, x, y, z]
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem initial {s : State} {c st w sp fp k8 src dst : BitVec 32} {n : Nat} (icb : Block)
    (env : Env c st w sp fp k8 s) (rounds : k8.toNat = 10 ∨ k8.toNat = 12 ∨ k8.toNat = 14)
    (rs : s.gpr .r4 = src) (rn : s.gpr .r5 = BitVec.ofNat 32 n) (rt : s.gpr .r6 = dst)
    (readable : DataOk st w sp s src n) (writable : DataW c st w sp fp k8 s dst n)
    (mode : CrMode true c st w sp src dst n) :
    CrMidG true c st w sp fp k8 k8.toNat icb 0 src dst n s.mem 0 s :=
  ⟨env, Nat.zero_le _, by simpa using rs, by simpa using rn, by simpa using env.r8,
    rounds, writable, fun hc => by simpa using hc,
    fun _ => by simp [bytesAt]; rfl, by simp, .inr (by decide), Frame.refl _ _,
    fun _ => by simpa using rt, readable, mode⟩

/-- The payload instructions set up the two pointers and encrypt from the
original source memory, including when the destination has the same address. -/
theorem payload_wp {b s : State} {c st w sp fp : BitVec 32} {icb : Block}
    (layout : Lay c st w sp) (env : Env c st w sp fp (b.gpr .r1) s)
    (rounds : (b.gpr .r1).toNat = 10 ∨ (b.gpr .r1).toNat = 12 ∨ (b.gpr .r1).toNat = 14)
    (hk : ArgsKeep 7 b s) (fit : b.sp.toNat + 4 * 7 ≤ 2 ^ 32) (rd : args b 7 ∈ b.rd)
    (src : DataOk st w sp s (arg b 5) (arg b 3).toNat)
    (dst : DataW c st w sp fp (b.gpr .r1) s (arg b 2) (arg b 3).toNat)
    (mode : CrMode true c st w sp (arg b 5) (arg b 2) (arg b 3).toNat) :
    WP isa (.seq (.block cryptArgs) cryptTo) s
      (CrOutG true c st w sp fp (b.gpr .r1) (b.gpr .r1).toNat icb 0
        (arg b 5) (arg b 2) (arg b 3).toNat s.mem) := by
  obtain ⟨t, run, h4, h5, h6, regs, keep⟩ := cryptArgs_run hk fit rd
  refine WP.seq (WP.of_runBlock ⟨t, run, ?_⟩)
  have et := env.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact regs _ (by decide) (by decide) (by decide))
    keep.sp keep.rd keep.wr
  rw [← keep.mem]
  apply cryptTo_ok layout
  exact initial icb et rounds h4 (by simpa using h5) h6 (src.of_eq keep.rd keep.wr)
    (dst.of_eq keep.rd keep.wr) mode

end VG.Proof.AesGcm.Arm.Contiguous

end

/-! The contiguous seal authenticates the ciphertext written by the payload. -/

@[expose] public section
namespace VG.Proof.AesGcm.Arm.Contiguous
open VG VG.Arm VG.Impl.AesGcm.Arm
open VG.Impl.AesGcm.Arm.Contiguous
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm

private theorem extendSafe {r stk : Region} {regions : List Region}
    (safe : ∀ q ∈ regions, r.Disjoint q) (stack : r.Disjoint stk) :
    ∀ q ∈ regions ++ [stk], r.Disjoint q := by
  intro q h
  rcases List.mem_append.mp h with old | tail
  · exact safe q old
  · exact List.mem_singleton.mp tail ▸ stack

abbrev source (b : State) := bytesAt b.mem (State.addr (arg b 5)) (arg b 3).toNat

structure Layout (b : State) : Prop where
  basic : onePre 7 6 b
  writable : (⟨State.addr (arg b 2), (arg b 3).toNat⟩ : Region) ∈ b.wr
  readable : DataOk (oSt b 6) (arg b 6) b.sp b (arg b 5) (arg b 3).toNat
  mode : CrMode true (b.gpr .r0) (oSt b 6) (arg b 6) b.sp (arg b 5) (arg b 2) (arg b 3).toNat
  tagW : (⟨State.addr (arg b 4), 16⟩ : Region) ∈ b.wr
  tagDst : (⟨State.addr (arg b 2), (arg b 3).toNat⟩ : Region).Disjoint ⟨State.addr (arg b 4), 16⟩
  tagWork : (⟨State.addr (arg b 4), 16⟩ : Region).Disjoint ⟨State.addr (arg b 6), 2560⟩
  tagFit : (arg b 4).toNat + 16 ≤ 2 ^ 32

theorem body_wp [VG.Proof.Gcm.Arm.GhashLaw] {b : State} (h : Layout b) :
    WP isa body b fun z => abiPreserved b z ∧
      encryptWith (sealCipher b) (sealH b) 16 (sealNonce b) (source b) (sealAad b) =
      (sealData b z, bytesAt z.mem (State.addr (arg b 4)) 16) := by
  have one := h.basic
  have lay := oneLay one
  obtain ⟨_, spFit, stackCtx, stackSt, stackWork, _, _⟩ := h.mode
  have rounds := one.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have argFit := one.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine WP.seq (one1_wp one (by decide) (by decide) fun u entry => WP.seq ((oneAad_ok one (by decide) entry).mono fun v aad => ?_))
  have env := aad.env
  let counter := inc32 (j0 (sealH b) (sealNonce b))
  have dst := one_dataW one h.writable aad.args (b.gpr .r11) (b.gpr .r1)
  have payload := payload_wp (icb := counter) lay env rounds aad.args argFit one.1.2.2.2
    (h.readable.of_eq aad.args.rd aad.args.wr) dst h.mode
  have combined := WP.with_rdwr payload
  rw [WP.seq_iff] at combined
  refine WP.seq (combined.mono fun s crypt => WP.seq (crypt.mono fun z ⟨out, rd, wr, sp⟩ => ?_))
  have initSafe {r : Region} (w : r.Disjoint ⟨State.addr (arg b 6), 2560⟩)
      (stack : (below b.sp).Disjoint r) :
      ∀ q ∈ [savedR (arg b 6)] ++ j0Frame (oSt b 6) (arg b 6) b.sp, r.Disjoint q := by
    intro q hq
    rcases List.mem_append.mp hq with first | rest
    · exact List.mem_singleton.mp first ▸ w.sub_right (Lay.wSub (by decide))
    · exact one_dataJ0 one w stack q rest
  have initFrame := (entry.frame.mono fun r hr => List.mem_append_left (j0Frame (oSt b 6) (arg b 6) b.sp) hr).trans
    (aad.frame.mono fun r hr => List.mem_append_right [savedR (arg b 6)] hr)
  have cipher := ciph_keep initFrame (initSafe lay.cw' lay.kc) rounds
  have plain := bytesAt_frame initFrame (initSafe h.readable.w h.readable.stk) (Nat.le_of_lt h.readable.lt)
  have cSafe := extendSafe (ctx_crFrame lay dst) stackCtx.symm
  have stateSafe (d k : Nat) (bound : d+k ≤ 48) :=
    extendSafe (stp_crFrame lay dst (d:=d) (k:=k) bound)
      ((stackSt.sub_right (Lay.stSub (by omega : d+k≤80))).symm)
  have savedSafe := extendSafe (saved_crFrame lay dst)
    ((stackWork.sub_right (Lay.wSub (by decide : 128+36≤2560))).symm)
  have argSafe : ∀ r ∈ crFrameG true (oSt b 6) (arg b 6) b.sp (arg b 2) (arg b 3).toNat,
      (args b 7).Disjoint r := by
    apply extendSafe _ (below12_args b argFit spFit).symm
    intro r hr
    simp only [crFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact one.2.1.2.2 _ h.writable
    · rw [oSt_addr one, add_ofNat_assoc]
      exact (one.2.2.2.2.2.2.2.2.2.2.1.sub_left (Lay.wSub (by decide))).symm
    · exact (one.2.2.2.2.2.2.2.2.2.2.1.sub_left (Lay.wSub (by decide))).symm
    · exact (below_args b argFit).symm
  have c0 := Proof.Gcm.ctr_zero v.mem _ (State.addr (oSt b 6) + 64#64)
    (ciphOf v.mem (State.addr (b.gpr .r0)) (b.gpr .r1).toNat) aad.cb
  have rem := Nat.mod_lt (sealAad b ++ zeros (padLen (sealAad b).length)).length (by decide : 0 < 16)
  have ready : TagReady 7 6 b z (source b) := by
    refine ⟨out.env, aad.args.frame argFit out.frame argSafe ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_,
      (entry.saved.frame aad.frame (saved_j0Frame lay)).frame out.frame savedSafe⟩
    · exact out.env.sp.trans env.sp.symm
    · exact rd
    · exact wr
    · rw [blockAt_frame out.frame (fun r hr => (cSafe r hr).sub_left (Lay.ctxSub (by decide)))]; exact aad.hH
    · exact aad.abs.congr (blockAt_frame out.frame (stateSafe 16 16 (by decide)))
        (bytesAt_frame out.frame (stateSafe 32 _ (by change 32 + (sealAad b ++ zeros (padLen (sealAad b).length)).length % 16 ≤ 48; omega)) (by omega))
    · rw [blockAt_frame out.frame (fun r hr => by simpa only [BitVec.add_zero] using stateSafe 0 16 (by decide) r hr)]; exact aad.j
    · exact (ciph_frame out.frame cSafe rounds).trans cipher
    · rw [sealData, out.out c0, Proof.Gcm.gctr_eq, cipher, plain]
  exact seal_tag_wp one (by decide) h.tagW h.tagDst h.tagWork h.tagFit ready

end VG.Proof.AesGcm.Arm.Contiguous

end

/-! The two-pointer seal prepares a fixed six-word frame in A32 or Thumb-2. -/

@[expose] public section
namespace VG.Proof.AesGcm.Arm.Contiguous

open VG VG.Arm VG.Arm.Scrub VG.Impl.AesGcm.Arm.Contiguous

def slots : Args.Slots where
  count := 6
  bytes := 2592
  index j := ([0, 1, 3, 4, 5, 2] : List Nat)[j]!
  indexLt := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with h|h|h|h|h|h <;> subst h <;> decide
  header := by decide
  imm := by decide
  small := by decide

theorem frameArgs_run {u : State} (L : Args.Layout slots u) :
    ∃ t, execBlock isa frameArgs u = some (t, slots.frameTrace u.sp) ∧ Args.Ready slots u t :=
  Args.frameArgs_run L

theorem codeOk : CodeOk sealContiguous 2608 := by lit_decide

end VG.Proof.AesGcm.Arm.Contiguous

end

/-! Both address layouts run the same public AES-GCM control flow. -/
@[expose] public section
namespace VG.Proof.AesGcm.Arm.Contiguous
open VG VG.Arm VG.Impl.AesGcm.Arm VG.Impl.AesGcm.Arm.Contiguous

variable {t₀ : State} {c st w sp : BitVec 32} {R : Nat}

theorem load_wp (hf : t₀.sp.toNat + 4 * 7 ≤ 2 ^ 32) (hin : args t₀ 7 ∈ t₀.rd) {s : State}
    (hs : FT 7 t₀ c st w sp R s) :
    WP isa (.block cryptArgs) s fun s' => FT 7 t₀ c st w sp R s' ∧
      s'.gpr .r4 = arg t₀ 5 ∧ s'.gpr .r5 = arg t₀ 3 ∧ s'.gpr .r6 = arg t₀ 2 := by
  obtain ⟨fp, he, hk⟩ := hs
  obtain ⟨s', run, h4, h5, h6, g, k⟩ := cryptArgs_run hk hf hin
  exact WP.of_runBlock ⟨s', run, ⟨fp, he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact g _ (by decide) (by decide) (by decide)) k.sp k.rd k.wr,
    hk.of_eq k.mem k.sp k.rd k.wr⟩, h4, h5, h6⟩

theorem payload_rel {s₀ s₀' : State} (ho : Layout s₀) (ho' : Layout s₀')
    (hq : onePub 7 s₀ s₀') :
    RelCT isa (fun a b => OF 7 6 s₀ s₀ a ∧ OF 7 6 s₀ s₀' b) (.seq (.block cryptArgs) cryptTo)
      fun a b => OF 7 6 s₀ s₀ a ∧ OF 7 6 s₀ s₀' b := by
  obtain ⟨q₀, q₁, q₂, q₃, q₄, qa⟩ := id hq
  have h0 := ho.basic
  have h0' := ho'.basic
  have L := oneLay h0
  have spf := h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have spf' := h0'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hin : args s₀ 7 ∈ s₀.rd := h0.1.2.2.2
  have hin' : args s₀' 7 ∈ s₀'.rd := h0'.1.2.2.2
  have e4 : arg s₀' 6 = arg s₀ 6 := (qa 6 (by decide)).symm
  have est : oSt s₀' 6 = oSt s₀ 6 := by show arg s₀' _ + _ = arg s₀ _ + _; rw [e4]
  let D1 : State → State → Prop := fun t₀ s => OF 7 6 s₀ t₀ s ∧ s.gpr .r4 = arg s₀ 5 ∧
    s.gpr .r5 = arg s₀ 3 ∧ s.gpr .r6 = arg s₀ 2
  have x1 := rel_agree (F := OF 7 6 s₀ s₀) (F' := OF 7 6 s₀ s₀')
    (G := D1 s₀) (G' := D1 s₀')
    (argTaint [] 28) (c := .block cryptArgs)
    (fun _ _ ⟨_, _, a⟩ ⟨_, _, b⟩ => a.agree b q₀ spf qa (one_hw h0) (one_hw h0') (by simp))
    ⟨_, by taint_decide⟩
    (fun s h => load_wp spf hin h)
    (fun s h => WP.mono (load_wp spf' hin' h) fun s' ⟨y₁, y₂, y₃, y₄⟩ =>
      ⟨y₁, by rw [y₂, qa 5 (by decide)], by rw [y₃, qa 3 (by decide)], by rw [y₄, qa 2 (by decide)]⟩)
  have eR : (s₀'.gpr .r1).toNat = (s₀.gpr .r1).toNat := by rw [q₂]
  have ek : ∀ t : State, (t.gpr .r1).toNat = (s₀.gpr .r1).toNat →
      t.gpr .r1 = BitVec.ofNat 32 (s₀.gpr .r1).toNat := fun t e => by rw [← e]; simp
  have run : ∀ {t : State} (hot : Layout t) (ec : t.gpr .r0 = s₀.gpr .r0)
      (ew : arg t 6 = arg s₀ 6) (esp : t.sp = s₀.sp) (eR : (t.gpr .r1).toNat = (s₀.gpr .r1).toNat)
      (eS : arg t 5 = arg s₀ 5) (eT : arg t 2 = arg s₀ 2) (en : arg t 3 = arg s₀ 3) {s : State} (h : D1 t s),
      CrMG true (s₀.gpr .r0) (oSt s₀ 6) (arg s₀ 6) s₀.sp (BitVec.ofNat 32 (s₀.gpr .r1).toNat)
        (s₀.gpr .r1).toNat (arg s₀ 5) (arg s₀ 2) (arg s₀ 3).toNat 0 0 s ∧
      WP isa cryptTo s (OF 7 6 s₀ t) := fun {t} hot ec ew esp eR eS eT en s h => by
    have est : oSt t 6 = oSt s₀ 6 := congrArg (· + 16#32) ew
    obtain ⟨⟨fp, env, argsKept⟩, rs, rn, rt⟩ := h
    have ownEnv : Env (t.gpr .r0) (oSt t 6) (arg t 6) t.sp fp (t.gpr .r1) s := by
      rw [ec, est, ew, esp, ek t eR]; exact env
    have mid := initial (Spec.Gcm.blockAt s.mem 0) ownEnv
      hot.basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (rs.trans eS.symm) (by rw [rn, en]; simp) (rt.trans eT.symm)
      (hot.readable.of_eq argsKept.rd argsKept.wr) (one_dataW hot.basic hot.writable argsKept fp _) hot.mode
    have safe : ∀ r ∈ crFrameG true (oSt t 6) (arg t 6) t.sp (arg t 2) (arg t 3).toNat,
        (args t 7).Disjoint r := by
      intro r hr
      rcases List.mem_append.mp hr with old | stack
      · exact one_argsCr hot.basic hot.writable r old
      · exact List.mem_singleton.mp stack ▸ (below12_args t
          hot.basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hot.mode.2.1).symm
    constructor
    · refine ⟨fp, Spec.Gcm.blockAt s.mem 0, 0, s.mem, rfl, ?_⟩
      rw [← ec, ← est, ← ew, ← esp, ← ek t eR, ← eS, ← eT, ← en, ← eR]
      exact mid
    · exact (WP.with_rdwr (cryptTo_ok (oneLay hot.basic) mid)).mono fun z ⟨out, rd, wr, sp⟩ =>
        ⟨fp, by rw [← ec, ← est, ← ew, ← esp, ← ek t eR]; exact out.env,
          argsKept.frame hot.basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 out.frame safe sp rd wr⟩
  have r₀ := @run s₀ ho rfl rfl rfl rfl rfl rfl rfl
  have r₁ := @run s₀' ho' q₁.symm e4 q₀.symm eR (qa 5 (by decide)).symm (qa 2 (by decide)).symm
    (qa 3 (by decide)).symm
  have x2 := rel_wp (F := D1 s₀) (F' := D1 s₀') (G := OF 7 6 s₀ s₀)
    (G' := OF 7 6 s₀ s₀')
    (rel_of_ct (cryptTo_ct L) (fun s h => (r₀ h).1) (fun s h => (r₁ h).1))
    (fun s h => (r₀ h).2) (fun s h => (r₁ h).2)
  exact x1.seq x2

theorem body_rel [VG.Proof.Gcm.Arm.GhashLaw] {s₀ s₀' : State} (h0 : Layout s₀) (h0' : Layout s₀') (hq : onePub 7 s₀ s₀') :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') body fun _ _ => True := by
  obtain h6 : onePre 7 6 s₀ := h0.basic
  obtain h6' : onePre 7 6 s₀' := h0'.basic
  have hq6 : onePub 7 s₀ s₀' := hq
  obtain ⟨q₀, q₁, q₂, q₃, q₄, qa⟩ := id hq6
  obtain L := oneLay h6
  have spf := h6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have spf' := h6'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain a := rel_agree (F := fun s => s = s₀) (F' := fun s => s = s₀') (G := SO1 7 6 s₀) (G' := SO1 7 6 s₀')
    (argTaint [.r0, .r1, .r2, .r3] (4 * 7)) (c := .block (oneEntry 24))
    (one_entry_agree (by simp) h6 h6' hq6) ⟨_, by taint_decide⟩
    (fun s e => by rw [e]; exact one1_wp h6 (by decide) (by decide) fun _ h => h)
    (fun s e => by rw [e]; exact one1_wp h6' (by decide) (by decide) fun _ h => h)
  -- the tag copied out
  let W : State → Prop := fun s => s.gpr .r7 = arg s₀ 6
  obtain c := rel_agree (F := OF 7 6 s₀ s₀) (F' := OF 7 6 s₀ s₀') (G := W) (G' := W) (argTaint [.r7] (4 * 7))
    (c := .block tagOut)
    (fun s s' ⟨_, he, hk⟩ ⟨_, he', hk'⟩ => hk.agree hk' q₀ spf qa (one_hw h6) (one_hw h6') fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [he.r7, he'.r7]) ⟨_, by taint_decide⟩
    (fun s ⟨_, he, hk⟩ => tagOut_wp L (by decide) he hk spf h6.1.2.2.2 h0.tagW h0.tagFit
      (h0.tagWork.sub_right (Region.sub_prefix (by decide))))
    (fun s ⟨_, he, hk⟩ => tagOut_wp L (by decide) he hk spf' h6'.1.2.2.2 h0'.tagW h0'.tagFit
      (by rw [qa 6 (by decide)]; exact h0'.tagWork.sub_right (Region.sub_prefix (by decide))))
  obtain ⟨_, hB⟩ : ∃ h, (taint.check (Taint.ofRegs [.r7]) (.block restore) h).isSome = true := ⟨_, by taint_decide⟩
  obtain d := RelCT.taint (A := taint) (P := fun s₁ s₂ => W s₁ ∧ W s₂) (c := .block restore)
    (Taint.ofRegs [.r7]) (fun s₁ s₂ h => Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [h.1, h.2]) hB
  have p := payload_rel h0 h0' hq6
  have tail := (oneTag_rel h6 h6' hq6 (by decide) (by decide) (o:=0) (.inl rfl)).seq (c.seq d)
  have joined := p.seq tail
  exact a.seq ((oneAad_rel h6 h6' hq6 (by decide) (by decide)).seq (by
    intro x y z z' t t' pre ex ex'
    cases ex with | seq l r =>
      cases r with | seq m n =>
        cases ex' with | seq l' r' =>
          cases r' with | seq m' n' =>
            simpa [List.append_assoc] using joined _ _ _ _ _ _ pre (.seq (.seq l m) n) (.seq (.seq l' m') n')))

end VG.Proof.AesGcm.Arm.Contiguous

end

/-! Functional correctness of the two-pointer ARM entry, including frame allocation and cleanup. -/
@[expose] public section
namespace VG.Proof.AesGcm.Arm.Contiguous.Caller
open VG VG.Arm VG.Arm.FrameStack VG.Impl.AesGcm.Arm.Contiguous
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm

abbrev ctx (s : State) : Region := ⟨State.addr (s.gpr .r0), 256⟩
abbrev nonce (s : State) : Region := ⟨State.addr (s.gpr .r2), (s.gpr .r3).toNat⟩
abbrev aad (s : State) : Region := ⟨State.addr (stackArg s 0), (stackArg s 1).toNat⟩
abbrev length (s : State) := (stackArg s 4).toNat
abbrev src (s : State) : Region := ⟨State.addr (stackArg s 2), length s⟩
abbrev dst (s : State) : Region := ⟨State.addr (stackArg s 3), length s⟩
abbrev tag (s : State) : Region := ⟨State.addr (stackArg s 5), 16⟩
abbrev incoming (s : State) : Region := ⟨State.addr s.sp, 24⟩
abbrev stkR (s : State) : Region := ⟨State.addr s.sp - 2608#64, 2608⟩

structure Fits (o : State) : Prop where
  down : 2608 ≤ o.sp.toNat
  up : o.sp.toNat + 24 ≤ 2^32

structure Layout (o : State) : Prop extends Fits o where
  ctxRead : ctx o ∈ o.rd
  nonceRead : nonce o ∈ o.rd
  aadRead : aad o ∈ o.rd
  arguments : incoming o ∈ o.rd
  srcRead : src o ∈ o.rd ∨ stackArg o 2 = stackArg o 3
  dstWrite : dst o ∈ o.wr
  tagWrite : tag o ∈ o.wr
  apart : stackArg o 2 = stackArg o 3 ∨ (src o).Disjoint (dst o)
  ctxOut : (ctx o).Disjoint (dst o)
  nonceOut : (nonce o).Disjoint (dst o)
  aadOut : (aad o).Disjoint (dst o)
  outTag : (dst o).Disjoint (tag o)
  stack : ∀ r ∈ [ctx o, nonce o, aad o, src o, dst o, tag o], (stkR o).Disjoint r
  ctxFit : (o.gpr .r0).toNat + 256 ≤ 2^32
  nonceFit : (o.gpr .r2).toNat + (o.gpr .r3).toNat ≤ 2^32
  aadFit : (stackArg o 0).toNat + (stackArg o 1).toNat ≤ 2^32
  srcFit : (stackArg o 2).toNat + length o ≤ 2^32
  dstFit : (stackArg o 3).toNat + length o ≤ 2^32
  tagFit : (stackArg o 5).toNat + 16 ≤ 2^32
  rounds : roundsOk o

abbrev sp (o : State) := o.sp - 2592#32
abbrev work (o : State) := sp o+32#32
abbrev part (o : State) (d n : Nat) : Region := ⟨(stkR o).base+BitVec.ofNat 64 d,n⟩
abbrev workR (o : State) : Region := ⟨State.addr (work o),2560⟩
abbrev argsR (o : State) : Region := ⟨State.addr (sp o),28⟩

theorem Fits.ptr {o : State} (h : Fits o) : (sp o).toNat=o.sp.toNat-2592 :=
  sub_toNat' (by have := h.down; omega)

theorem Fits.addr {o : State} (h : Fits o) : State.addr (sp o)=(stkR o).base+16#64 := by
  have a := addr_sub' (x:=o.sp) (k:=2592) (by have := h.down; omega)
  change State.addr (o.sp-BitVec.ofNat 32 2592) = State.addr o.sp-2608#64+16#64
  rw [a,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem Fits.workAddr {o : State} (h : Fits o) : State.addr (work o)=(stkR o).base+48#64 := by
  change sa (sp o) 32=_
  rw [sa_eq (by have := h.ptr; have := h.up; omega),h.addr,BitVec.add_assoc]; rfl

theorem Fits.workNat {o : State} (h : Fits o) : (work o).toNat=(sp o).toNat+32 := by
  have := h.ptr
  have := h.up
  rw [work,BitVec.toNat_add, Nat.mod_eq_of_lt (by change _+32<2^32; omega)]
  rfl

theorem Fits.argsEq {o : State} (h : Fits o) : argsR o=part o 16 28 := congrArg (fun p => Region.mk p 28) h.addr
theorem Fits.workEq {o : State} (h : Fits o) : workR o=part o 48 2560 := congrArg (fun p => Region.mk p 2560) h.workAddr

theorem Fits.belowEq {o : State} (h : Fits o) : below (sp o)=part o 8 8 := by
  change (Region.mk (State.addr _ - 8#64) 8)=_
  rw [h.addr]; congr 1
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem Fits.below12Eq {o : State} (h : Fits o) : below12 (sp o)=part o 4 12 := by
  change (Region.mk (State.addr _ - 12#64) 12)=_
  rw [h.addr]; congr 1
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem sub (o : State) {d n : Nat} (h : d+n≤2608) : (part o d n).Sub (stkR o) :=
  Offset.sub_base _ h

theorem disj (o : State) {d n e k : Nat} (sep : d+n≤e ∨ e+k≤d) (dn : d+n≤2608) (ek : e+k≤2608) :
    (part o d n).Disjoint (part o e k) := Offset.disjoint _ sep (by omega) (by omega)

theorem allocatedSlots {o : State} (h : Layout o) : Args.Layout slots (allocState 2592 o) := by
  have n := h.toFits.ptr
  have up := h.up
  have down := h.down
  refine ⟨by change (sp o).toNat + 2616 ≤ 2^32; omega, ?_, ?_⟩
  · intro j hj
    have index := slots.indexLt j hj
    change slots.index j < 6 at index
    have shift : sa (sp o) (slots.source j) = State.addr o.sp + BitVec.ofNat 64 (4 * slots.index j) := by
      change State.addr (o.sp - 2592#32 + BitVec.ofNat 32 (2592+4*slots.index j)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      exact sa_eq (by omega)
    exact ⟨incoming o, List.mem_append_left _ h.arguments, by change (incoming o).Contains (sa (sp o) (slots.source j)) 4; rw [shift]; exact Offset.contains_base _ (by omega) (by omega)⟩
  · intro d hd
    change d+4 ≤ 32 at hd
    refine ⟨_, List.mem_cons_self .., ?_⟩
    change (Region.mk (State.addr (sp o)) 2592).Contains (sa (sp o) d) 4
    rw [sa_eq (by omega)]
    exact Offset.contains_base _ (by omega) (by omega)

def narrow (o t : State) := t.withRegions (o.rd ++ [argsR o]) [dst o, tag o, workR o]
abbrev Prepared (o t : State) := Args.Ready slots (allocState 2592 o) t

theorem Prepared.word {o t : State} (p : Prepared o t) {i : Nat} (hi : i<6) :
    arg (narrow o t) i = stackArg o (slots.index i) := by
  change t.mem.readW (sa t.sp (4*i)) 32 = o.mem.readW (sa o.sp (4*slots.index i)) 32
  rw [p.sp,p.words i hi]
  change o.mem.readW (State.addr (o.sp-2592#32+BitVec.ofNat 32 (2592+4*slots.index i))) 32 = _
  rw [BitVec.ofNat_add,←BitVec.add_assoc,BitVec.sub_add_cancel]

theorem Prepared.workspace {o t : State} (p : Prepared o t) : arg (narrow o t) 6 = work o := by
  change t.mem.readW (sa t.sp 24) 32 = _
  rw [p.sp]
  exact p.scratch

theorem Prepared.one {o t : State} (p : Prepared o t) (h : Layout o) :
    onePre 7 6 (narrow o t) := by
  let b := narrow o t
  have f := h.toFits
  have fp := f.ptr
  have down := f.down
  have up := f.up
  have argsE : args b 7 = argsR o := by
    change Region.mk (State.addr (t.sp + 0#32)) 28 = _
    rw [BitVec.add_zero,p.sp]; rfl
  have a0 : arg b 0 = stackArg o 0 := p.word (by decide)
  have a1 : arg b 1 = stackArg o 1 := p.word (by decide)
  have a2 : arg b 2 = stackArg o 3 := p.word (by decide)
  have a3 : arg b 3 = stackArg o 4 := p.word (by decide)
  have w : arg b 6 = work o := p.workspace
  have g (r : Reg) (hr : r ≠ .r12) : b.gpr r = o.gpr r := (p.regs _ hr).trans (allocState_gpr _ _ hr)
  have eSp : b.sp = sp o := p.sp
  have eBel : bel b = part o 8 8 := by change below b.sp = _; rw [eSp, f.belowEq]
  have wk : (workR o).Sub (stkR o) := f.workEq ▸ sub o (by decide)
  have ar : (argsR o).Sub (stkR o) := f.argsEq ▸ sub o (by decide)
  have bw : (part o 8 8).Disjoint (workR o) := by rw [f.workEq]; exact disj _ (.inl (by decide)) (by decide) (by decide)
  have aw : (argsR o).Disjoint (workR o) := by rw [f.argsEq,f.workEq]; exact disj _ (.inl (by decide)) (by decide) (by decide)
  have sk := h.stack (ctx o) (by simp)
  have sn := h.stack (nonce o) (by simp)
  have sa := h.stack (aad o) (by simp)
  have sd := h.stack (dst o) (by simp)
  have stg := h.stack (tag o) (by simp)
  change onePre 7 6 b
  simp only [onePre,roundsOk,g _ (by decide : Reg.r0 ≠ .r12),g _ (by decide : Reg.r1 ≠ .r12),
    g _ (by decide : Reg.r2 ≠ .r12),g _ (by decide : Reg.r3 ≠ .r12),a0,a1,a2,a3,w,argsE,eBel,eSp]
  have subBelow := sub o (d:=8) (n:=8) (by decide)
  refine ⟨?_, ?_, fun _ => h.ctxOut, (sk.sub_left wk).symm, fun _ => h.nonceOut,
    (sn.sub_left wk).symm, fun _ => h.aadOut, (sa.sub_left wk).symm, (sd.sub_left wk).symm,
    fun _ => (sd.sub_left ar).symm, aw.symm, sk.sub_left subBelow, sn.sub_left subBelow,
    sa.sub_left subBelow, sd.sub_left subBelow, bw, h.ctxFit, h.nonceFit, h.aadFit, h.dstFit,
    by rw [f.workNat]; omega, by omega, by omega, h.rounds⟩
  · change ctx o ∈ o.rd ++ [argsR o] ∧ nonce o ∈ o.rd ++ [argsR o] ∧ aad o ∈ o.rd ++ [argsR o] ∧ argsR o ∈ o.rd ++ [argsR o]
    simp [h.ctxRead, h.nonceRead, h.aadRead]
  · change dst o ∈ (o.rd ++ [argsR o]) ++ [dst o, tag o, workR o] ∧ workR o ∈ [dst o, tag o, workR o] ∧ _
    refine ⟨by simp, by simp, ?_⟩
    intro r hr
    change r ∈ [dst o, tag o, workR o] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact sd.sub_left ar
    · exact stg.sub_left ar
    · exact aw

theorem Prepared.layout {o t : State} (p : Prepared o t) (h : Layout o) :
    Contiguous.Layout (narrow o t) := by
  let b := narrow o t
  have f := h.toFits
  have fp := f.ptr
  have down := h.down
  have a2 : arg b 2 = stackArg o 3 := p.word (by decide)
  have a3 : arg b 3 = stackArg o 4 := p.word (by decide)
  have a4 : arg b 4 = stackArg o 5 := p.word (by decide)
  have a5 : arg b 5 = stackArg o 2 := p.word (by decide)
  have w : arg b 6 = work o := p.workspace
  have g (r : Reg) (hr : r ≠ .r12) : b.gpr r = o.gpr r := (p.regs _ hr).trans (allocState_gpr _ _ hr)
  have eSp : b.sp = sp o := p.sp
  have wk : (workR o).Sub (stkR o) := f.workEq ▸ sub o (by decide)
  have sk := h.stack (ctx o) (by simp)
  have ss := h.stack (src o) (by simp)
  have sd := h.stack (dst o) (by simp)
  have stg := h.stack (tag o) (by simp)
  have dc : (⟨State.addr (arg b 2), (arg b 3).toNat⟩ : Region) = dst o := by rw [a2, a3]
  have sc : (⟨State.addr (arg b 5), (arg b 3).toNat⟩ : Region) = src o := by rw [a5, a3]
  have tc : (⟨State.addr (arg b 4), 16⟩ : Region) = tag o := by rw [a4]
  have wc : (⟨State.addr (arg b 6), 2560⟩ : Region) = workR o := by rw [w]
  have one := p.one h
  change Contiguous.Layout b
  have sw : (src o).Disjoint ⟨State.addr (arg b 6),2560⟩ := wc ▸ (ss.sub_left wk).symm
  have canRead : src o ∈ b.rd ++ b.wr := by
    rcases h.srcRead with rd | eq
    · exact List.mem_append_left _ (List.mem_append_left _ rd)
    · have same : src o = dst o := congrArg (fun a => Region.mk (State.addr a) (length o)) eq
      rw [same]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have srcOk : DataOk (oSt b 6) (arg b 6) b.sp b (arg b 5) (arg b 3).toNat := by
    refine ⟨by rw [sc]; exact covers_of_mem canRead, (arg b 3).isLt, by rw [a5,a3]; exact h.srcFit,
      by rw [sc]; exact oSt_disj one sw, by rw [sc]; exact sw, ?_⟩
    rw [sc, eSp, f.belowEq]; exact ss.sub_left (sub _ (by decide))
  refine ⟨one, by rw [dc]; exact List.mem_cons_self .., srcOk, ?_, by rw [tc]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_, ?_⟩
  · have bk := sub o (d:=4) (n:=12) (by decide)
    have stkPos : (below12 b.sp) = part o 4 12 := by rw [eSp, f.below12Eq]
    have wkBelow : (part o 4 12).Disjoint (workR o) := by rw [f.workEq]; exact disj _ (.inl (by decide)) (by decide) (by decide)
    refine ⟨?_, by rw [eSp]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a5, a2, a3]; exact h.apart
    · rw [stkPos, g _ (by decide)]; exact sk.sub_left bk
    · exact oSt_disj one (by rw [stkPos, wc]; exact wkBelow)
    · rw [stkPos,wc]; exact wkBelow
    · rw [stkPos,sc]; exact ss.sub_left bk
    · rw [stkPos,dc]; exact sd.sub_left bk
  · rw [dc,tc]; exact h.outTag
  · rw [tc,wc]; exact (stg.sub_left wk).symm
  · rw [a4]; exact h.tagFit

theorem widen {o t : State} (h : Layout o) (p : Prepared o t) :
    Covers ((narrow o t).rd ++ (narrow o t).wr) (t.rd ++ t.wr) ∧ Covers (narrow o t).wr t.wr := by
  have f := h.toFits
  have rd : t.rd = o.rd := p.rd
  have wr : t.wr = ⟨State.addr (sp o),2592⟩ :: o.wr := p.wr
  have frame : Covers [⟨State.addr (sp o),2592⟩] t.wr := covers_of_mem (by rw [wr]; exact List.mem_cons_self ..)
  have wk : Covers [workR o] t.wr := by
    change Covers [Region.mk (sa (sp o) 32) 2560] _
    rw [sa_eq (by have := f.ptr; have := f.up; omega)]
    exact covers_off frame (by decide) (by decide)
  have out : Covers (narrow o t).wr t.wr := by
    apply covers_cons (covers_of_mem (by rw [wr]; exact List.mem_cons_of_mem _ h.dstWrite))
    apply covers_cons (covers_of_mem (by rw [wr]; exact List.mem_cons_of_mem _ h.tagWrite))
    exact wk
  refine ⟨covers_append' (covers_append' ?_ (covers_left (covers_prefix frame (by decide : 28≤2592)))) (covers_left out),out⟩
  intro x n hx
  obtain ⟨r,hr,inside⟩ := hx
  exact ⟨r,List.mem_append_left _ (rd ▸ hr),inside⟩

def Result (o z : State) : Prop :=
  encryptWith (sealCipher o) (sealH o) 16 (sealNonce o)
    (bytesAt o.mem (src o).base (length o)) (bytesAt o.mem (aad o).base (aad o).len) =
    (bytesAt z.mem (dst o).base (length o),bytesAt z.mem (tag o).base 16)

theorem Prepared.result {o t z : State} (p : Prepared o t) (h : Layout o)
    (result : encryptWith (sealCipher (narrow o t)) (sealH (narrow o t)) 16 (sealNonce (narrow o t))
      (source (narrow o t)) (sealAad (narrow o t)) =
      (sealData (narrow o t) z, bytesAt z.mem (State.addr (arg (narrow o t) 4)) 16)) : Result o z := by
  let b := narrow o t
  have g (r : Reg) (hr : r≠.r12) : b.gpr r=o.gpr r := (p.regs _ hr).trans (allocState_gpr _ _ hr)
  have a0 : arg b 0=stackArg o 0 := p.word (by decide)
  have a1 : arg b 1=stackArg o 1 := p.word (by decide)
  have a2 : arg b 2=stackArg o 3 := p.word (by decide)
  have a3 : arg b 3=stackArg o 4 := p.word (by decide)
  have a4 : arg b 4=stackArg o 5 := p.word (by decide)
  have a5 : arg b 5=stackArg o 2 := p.word (by decide)
  have old : Frame [stkR o] o.mem b.mem := p.frame.sub (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    change (Region.mk (State.addr (sp o)) 32).Sub (stkR o)
    rw [h.toFits.addr]; exact sub o (by decide))
  have agree (r : Region) (hr : r ∈ [ctx o, nonce o, aad o, src o, dst o, tag o]) :
      SealBuffers.Agree b.mem o.mem r.base r.len := by
    intro x hx
    exact old x fun q hq inside => (h.stack r hr) x (List.mem_singleton.mp hq ▸ inside) hx
  change SealBuffers.Equation (State.addr (b.gpr .r0)) (State.addr (b.gpr .r2)) (State.addr (arg b 0))
    (State.addr (arg b 5)) (State.addr (arg b 2)) (State.addr (arg b 4)) (b.gpr .r1).toNat
    (b.gpr .r3).toNat (arg b 1).toNat (arg b 3).toNat b.mem z.mem at result
  rw [g _ (by decide : Reg.r0 ≠ .r12), g _ (by decide : Reg.r2 ≠ .r12),
    g _ (by decide : Reg.r1 ≠ .r12), g _ (by decide : Reg.r3 ≠ .r12),
    a0, a5, a2, a4, a1, a3] at result
  have rounds : (o.gpr .r1).toNat ≤ 15 := by rcases h.rounds with a | a | a <;> omega
  exact (SealBuffers.input_congr rounds (agree (ctx o) (by simp)) (agree (nonce o) (by simp))
    (agree (aad o) (by simp)) (agree (src o) (by simp))).mp result

theorem entry_wp [VG.Proof.Gcm.Arm.GhashLaw] {o : State} (h : Layout o) :
    WP isa sealContiguous o fun z => abiPreserved o z ∧ Result o z := by
  have f := h.toFits
  refine WP.alloc ⟨by decide,by decide,by decide,by decide⟩ (by have := f.down; omega) ?_
  obtain ⟨t,head,p⟩ := frameArgs_run (allocatedSlots h)
  refine WP.seq ⟨_,t,Exec.block head,?_⟩
  obtain ⟨tr,z,run,abi,res⟩ := body_wp (Prepared.layout p h)
  obtain ⟨r,w⟩ := widen h p
  have wide := VG.Arm.Exec.widen run r w
  refine ⟨tr,z.withRegions t.rd t.wr,wide,?_⟩
  intro m u fm
  have frameSub : (Region.mk (State.addr (sp o)) 2592).Sub (stkR o) := by rw [f.addr]; exact sub o (by decide)
  have mem (r : Region) (hr : r∈[ctx o,nonce o,aad o,src o,dst o,tag o]) (fit : r.len ≤ 2^64) :
      bytesAt m r.base r.len = bytesAt z.mem r.base r.len := bytesAt_frame fm
        (fun q hq => List.mem_singleton.mp hq ▸ ((h.stack r hr).sub_left frameSub).symm) fit
  refine ⟨⟨fun r hr => (abi.1 r hr).trans
    ((p.regs _ (ne_r12_of_preserved hr)).trans (allocState_gpr _ _ (ne_r12_of_preserved hr))),?_⟩,?_⟩
  · change z.sp+2592#32 = o.sp
    rw [abi.2]; change t.sp+2592#32=o.sp
    rw [p.sp]; exact BitVec.sub_add_cancel _ _
  · change _ = (bytesAt m (dst o).base (dst o).len, bytesAt m (tag o).base (tag o).len)
    rw [mem (dst o) (by simp) (by change (stackArg o 4).toNat≤2^64; have := (stackArg o 4).isLt; omega),
      mem (tag o) (by simp) (by decide : 16≤2^64)]
    exact Prepared.result p h res

/-- The detached tag and ciphertext computed under each represented AES key,
at the original caller's addresses. -/
theorem keyed [VG.Proof.Gcm.Arm.GhashLaw] {o : State} (h : Layout o) :
    WP isa sealContiguous o fun z => abiPreserved o z ∧ ∀ key,
      KeyRounds o.mem (ctx o).base (o.gpr .r1).toNat key →
      aesGcmEncrypt key 16 (sealNonce o) (bytesAt o.mem (src o).base (length o))
        (bytesAt o.mem (aad o).base (aad o).len) =
        (bytesAt z.mem (dst o).base (length o), bytesAt z.mem (tag o).base 16) :=
  (entry_wp h).mono fun _ ⟨abi, result⟩ => ⟨abi, fun _ hk => SealBuffers.keyed hk result⟩

theorem prepared_public {o o' t t' : State} (p : Prepared o t) (p' : Prepared o' t')
    (pub : onePub 6 o o') : onePub 7 (narrow o t) (narrow o' t') := by
  obtain ⟨spEq, c, r, nonceEq, lenEq, argsEq⟩ := pub
  have stack : (sp o) = sp o' := congrArg (· - 2592#32) spEq
  have reg (x : Reg) (hr : x≠.r12) (eq : o.gpr x=o'.gpr x) :
      (narrow o t).gpr x = (narrow o' t').gpr x :=
    ((p.regs x hr).trans (allocState_gpr _ _ hr)).trans
      (eq.trans ((p'.regs x hr).trans (allocState_gpr _ _ hr)).symm)
  refine ⟨p.sp.trans (stack.trans p'.sp.symm),reg _ (by decide) c,reg _ (by decide) r,
    reg _ (by decide) nonceEq,reg _ (by decide) lenEq,?_⟩
  intro i hi
  by_cases ordinary : i<6
  · rw [p.word ordinary,p'.word ordinary]
    exact argsEq _ (slots.indexLt i ordinary)
  · obtain rfl : i=6 := by omega
    rw [p.workspace,p'.workspace]
    exact congrArg (· + 32#32) stack

theorem entry_rel [VG.Proof.Gcm.Arm.GhashLaw] {o o' : State} (h : Layout o) (h' : Layout o')
    (pub : onePub 6 o o') : RelCT isa (fun a b => a = o ∧ b = o') sealContiguous (fun _ _ => True) := by
  apply Gather.rel_alloc
  obtain ⟨t,run,p⟩ := frameArgs_run (allocatedSlots h)
  obtain ⟨t',run',p'⟩ := frameArgs_run (allocatedSlots h')
  have spEq : (allocState 2592 o).sp=(allocState 2592 o').sp := congrArg (· - 2592#32) pub.1
  have fixed : RelCT isa (Gather.Eq2 (allocState 2592 o) (allocState 2592 o')) (.block frameArgs) Gather.TT := by
    rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ex ex'
    exact ⟨(ex.det (.block run)).1.trans ((congrArg slots.frameTrace spEq).trans (ex'.det (.block run')).1.symm),trivial⟩
  have v : WP isa (.block frameArgs) (allocState 2592 o) (fun z => z=t) := ⟨_,_,Exec.block run,rfl⟩
  have v' : WP isa (.block frameArgs) (allocState 2592 o') (fun z => z=t') := ⟨_,_,Exec.block run',rfl⟩
  refine Gather.rel_seq fixed v v' ?_
  rintro _ _ rfl rfl
  have ct := body_rel (Prepared.layout p h) (Prepared.layout p' h') (prepared_public p p' pub)
  obtain ⟨_,_,exec,_⟩ := body_wp (Prepared.layout p h)
  obtain ⟨_,_,exec',_⟩ := body_wp (Prepared.layout p' h')
  obtain ⟨r,w⟩ := widen h p
  obtain ⟨r',w'⟩ := widen h' p'
  have wide := VG.Arm.Exec.widen exec r w
  have wide' := VG.Arm.Exec.widen exec' r' w'
  rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ex ex'
  exact ⟨(ex.det wide).1.trans
    ((ct _ _ _ _ _ _ ⟨rfl,rfl⟩ exec exec').1.trans (ex'.det wide').1.symm), trivial⟩

end VG.Proof.AesGcm.Arm.Contiguous.Caller

/-! The contiguous contract at its ARM and Thumb-2 calling convention. -/

namespace VG.Proof.AesGcm.Arm.Contiguous.Caller
open VG VG.Arm VG.Impl.AesGcm.Arm.Contiguous

abbrev publicContract := Spec.Gcm.sealContiguousContract Arm.abi 2608

theorem public_pub {a b : State} (h : publicContract.pub a b) : onePub 6 a b := by
  sig_pub [publicContract, Spec.Gcm.sealContiguousContract, Spec.Gcm.sealContiguousSig,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, List.append_eq] at h
  obtain ⟨sp, r0, r1, r2, r3, a0, a1, a2, a3, a4, a5⟩ := h
  refine ⟨sp, r0, r1, r2, r3, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  exacts [a0, a1, a2, a3, a4, a5]

theorem public_wp [VG.Proof.Gcm.Arm.GhashLaw] {s : State} (layout : Layout s) :
    WP isa sealContiguous s fun t => abiPreserved s t ∧ publicContract.post s t := by
  apply (keyed layout).mono
  rintro t ⟨abi, encryption⟩
  refine ⟨abi, ?_⟩
  sig_post [publicContract, Spec.Gcm.sealContiguousContract, Spec.Gcm.sealContiguousSig,
    Spec.Gcm.sealContiguousPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, List.append_eq]
  exact encryption

theorem public_layout {s : State} (h : publicContract.pre s) : Layout s := by
  have widen (x y : BitVec 32) : (x.setWidth 64 = y.setWidth 64) ↔ x = y :=
    ⟨fun h => by simpa using congrArg (BitVec.setWidth 32) h, congrArg _⟩
  have small (x : BitVec 32) : x.toNat % 18446744073709551616 = x.toNat :=
    Nat.mod_eq_of_lt (by have := x.isLt; omega)
  by_cases eq : stackArg s 2 = stackArg s 3
  all_goals
    sig_pre [publicContract, Spec.Gcm.sealContiguousContract, Spec.Gcm.sealContiguousSig,
      Spec.Gcm.sealPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, List.append_eq,
      Sig.bufs, Sig.lists, Sig.alignedBufs, Sig.descs] at h
    simp [widen, small, eq, Sig.pairFacts, Sig.conj, List.filterMap_cons, and_assoc] at h
  case pos =>
    obtain ⟨down, up, rd, wr, kd, _, nd, _, ad, _, dt, _, _, sk, sn, sa, sd, st, _, kf, nf, af, df, tf, rounds⟩ := h
    have alias : src s = dst s := by simp [src, dst, eq]
    refine ⟨⟨down, by omega⟩, ?_, ?_, ?_, ?_, .inr eq, ?_, ?_, .inl eq, kd, nd, ad, dt,
      ?_, by omega, nf, af, ?_, df, by omega, rounds⟩
    · simp [rd, ctx, State.addr]
    · simp [rd, nonce, State.addr]
    · simp [rd, aad, State.addr]
    · simp [rd, incoming, stackArgAddr, State.addr]
    · simp [wr, dst, length, State.addr]
    · simp [wr, tag, State.addr]
    · simp only [List.forall_mem_cons, List.not_mem_nil, forall_false, implies_true, and_true, alias]
      exact ⟨sk, sn, sa, sd, sd, st⟩
    · simpa only [eq] using df
  case neg =>
    obtain ⟨down, up, rd, wr, kd, _, nd, _, ad, _, pd, _, dt, _, _, sk, sn, sa, ss, sd, st, _, kf, nf, af, sf, df, tf, rounds⟩ := h
    refine ⟨⟨down, by omega⟩, ?_, ?_, ?_, ?_, .inl ?_, ?_, ?_, .inr pd, kd, nd, ad, dt,
      ?_, by omega, nf, af, sf, df, by omega, rounds⟩
    · simp [rd, ctx, State.addr]
    · simp [rd, nonce, State.addr]
    · simp [rd, aad, State.addr]
    · simp [rd, incoming, stackArgAddr, State.addr]
    · simp [rd, src, length, State.addr]
    · simp [wr, dst, length, State.addr]
    · simp [wr, tag, State.addr]
    · simp only [List.forall_mem_cons, List.not_mem_nil, forall_false, implies_true, and_true]
      exact ⟨sk, sn, sa, ss, sd, st⟩

/-- A nonempty source and destination, with the tag in separate storage. -/
def witness (same : Bool) : State :=
  { mkSat (fun r => match r with | .r0 => 0x1000 | .r1 => 10 | .r2 => 0x2000 | _ => 0)
      ([⟨0x1000,256⟩, ⟨0x2000,0⟩, ⟨0,0⟩] ++
        (if same then [] else [⟨0x3000,16⟩]) ++ [⟨0x8000,24⟩])
      [⟨if same then 0x3000 else 0x4000,16⟩, ⟨0x5000,16⟩] with
    mem := fun a => if a = 0x8009 then 0x30 else if a = 0x800d then (if same then 0x30 else 0x40)
                    else if a = 0x8010 then 16 else if a = 0x8015 then 0x50 else 0 }

theorem witness_pre (same : Bool) : publicContract.pre (witness same) := by
  cases same <;>
    sig_pre [publicContract, Spec.Gcm.sealContiguousContract, Spec.Gcm.sealContiguousSig, Spec.Gcm.sealPre,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Sig.bufs, Sig.lists, Sig.alignedBufs, Sig.descs, List.append_eq]
  all_goals
    simp [witness, mkSat, Arm.stackArg, Arm.stackArgAddr, Arm.State.addr, Mem.readW, Mem.read]
    repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide

theorem public_verified [VG.Proof.Gcm.Arm.GhashLaw] : Verified target sealContiguous publicContract :=
  ⟨fun _ pre => public_wp (public_layout pre),
   fun _ _ _ _ _ _ p q pub run run' =>
     (entry_rel (public_layout p) (public_layout q) (public_pub pub) _ _ _ _ _ _ ⟨rfl,rfl⟩ run run').1,
   ⟨_, witness_pre true⟩⟩

/-- The final scrub preserves the only two exit regions observed by GCM. -/
theorem public_postOut : VG.Arm.Scrub.PostOut publicContract 0 := by
  apply VG.Arm.Scrub.postOut_of_local (leak := none) VG.Arm.Scrub.ScrubAbi.plain
  intro vs _ _ _ _ hlen hb h
  match_len vs, hlen with
  | [ctx, rounds, nonce, nl, aad, al, src, dst, len, tag], _ =>
    by_cases eq : src = dst
    all_goals
      simp only [Spec.Gcm.sealContiguousSig, Sig.bufs, eq, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk
      apply (h key hk).trans
      apply Prod.ext
      · first | exact (Scrub.bytesAt_of hb.2.2.2.1 (Scrub.len_le len)).symm | exact (Scrub.bytesAt_of hb.2.2.2.2.1 (Scrub.len_le len)).symm
      · first | exact (Scrub.bytesAt_of hb.2.2.2.2 (Nat.le_refl 16)).symm | exact (Scrub.bytesAt_of hb.2.2.2.2.2 (Nat.le_refl 16)).symm

open VG.Arm.Scrub VG.Arm.Rec in
/-- `vg_aes_gcm_seal_contiguous`, in its frame record. -/
theorem scrubbed [VG.Proof.Gcm.Arm.GhashLaw] :
    VerifiedScrubbed target (VG.Impl.Frame.Arm.framed 6 (VG.Impl.Scrub.Arm.scrubAll 0 2608 sealContiguous))
      (Spec.Gcm.sealContiguousContract Arm.abi (2608 + 32)) 0 :=
  framedAll (api := Spec.Gcm.sealContiguousApi)
    { code := sealContiguous, verified := public_verified }
    public_postOut (scrubSideF_of codeOk Scrub.frameOk_2608 _) (AesGcm.sealContiguous_local Arm.abi)

end VG.Proof.AesGcm.Arm.Contiguous.Caller
