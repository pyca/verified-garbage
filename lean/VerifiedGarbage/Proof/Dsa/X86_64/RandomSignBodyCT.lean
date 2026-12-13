module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Dsa.X86_64.Random
public import VerifiedGarbage.Proof.Bignum.X86_64.PubSetup
public import VerifiedGarbage.Proof.Dsa.RandomSignTraceResult
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignCall
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignEnv
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignPublic
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignRunning
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSingle
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
import VerifiedGarbage.Proof.Dsa.RandomSignTrace
import VerifiedGarbage.Proof.Dsa.X86_64.RandomClear
import VerifiedGarbage.Proof.Dsa.X86_64.RandomFrame
import VerifiedGarbage.Proof.Dsa.X86_64.RandomScan
import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignAttempt
import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignBody
import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignFinishAgreement
import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSampleCT
import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSingleCT
import VerifiedGarbage.Proof.Dsa.X86_64.SignificantCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import Aesop.BuiltinRules
meta import VerifiedGarbage.Impl.Dsa.X86_64.Random
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
meta import VerifiedGarbage.Proof.Bignum.X86_64.PubSetup
meta import VerifiedGarbage.Proof.Dsa.RandomSignTrace
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomClear
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomFrame
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomScan
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignAttempt
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignBody
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignCall
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignEnv
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignFinishAgreement
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignPublic
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignRunning
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSampleCT
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSingleCT
meta import VerifiedGarbage.Proof.Dsa.X86_64.SignificantCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! Public status and continuation facts after one signing attempt. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

def RandomSignStepPost {extra : Nat} {s : State} (h : RandomSignABI extra s)
    (hq : 1 < Spec.Dsa.decodeBE (randomQBytes s)) (used fuel : Nat) (t : State) : Prop :=
  (∃ remaining, RandomSignRunning h hq (used + (randomSignDraw (randomInput s) used).used) remaining t) ∧
  word t.mem (randomBase s) Random.oStatus = BitVec.ofNat 64 (randomSignAttemptStatus (randomInput s) used fuel) ∧
  (randomSignAttemptStatus (randomInput s) used fuel = 4 →
    RandomSignRunning h hq (used + (randomSignDraw (randomInput s) used).used) (fuel - 1) t)

theorem random_sign_step (S : Signer) {s t : State} {h : RandomSignABI S.stack s}
    {hq : 1 < Spec.Dsa.decodeBE (randomQBytes s)} {used fuel : Nat}
    (hr : RandomSignRunning h hq used fuel t) (hf : 0 < fuel) (hb : fuel < 2 ^ 64) (hv : RandomValid S s) :
    WP isa (RandomSign.attempt S.name S.code) t (RandomSignStepPost h hq used fuel) := by
  refine WP.mono (random_sign_attempt S hr hf hb hv) fun u hu => ?_
  cases hd : (randomSignDraw (randomInput s) used).scalar with
  | none =>
    simp only [RandomSignAttemptPost, hd] at hu
    obtain ⟨hr', hs⟩ := hu
    refine ⟨⟨fuel, hr'⟩, ?_, ?_⟩
    · simpa only [randomSignAttemptStatus, hd] using hs
    · intro he
      obtain ⟨_, k, hk, _⟩ := random_sign_attempt_continue hf he
      rw [hd] at hk
      contradiction
  | some k =>
    simp only [RandomSignAttemptPost, hd] at hu
    obtain ⟨hr', hs, _⟩ := hu
    refine ⟨⟨_, hr'⟩, ?_, ?_⟩
    · unfold randomSignAttemptStatus
      rw [hd]
      change word u.mem (randomBase s) Random.oStatus =
        BitVec.ofNat 64 (if (randomSingleResult s k).isSome then 1 else if fuel = 1 then 0 else 4)
      cases hk : (randomSingleResult s k).isSome <;> by_cases hn : fuel = 1 <;>
        simp only [hk, hn, Bool.false_eq_true, ite_true, ite_false] at hs ⊢ <;> exact hs
    · intro he
      obtain ⟨_, l, hl, hsign⟩ := random_sign_attempt_continue hf he
      rw [hd, Option.some.injEq] at hl
      subst l
      change randomSingleResult s k = none at hsign
      simpa only [hsign, Option.isSome_none, Bool.false_eq_true, ite_false] using hr'

theorem RandomSignStepPost.congr {extra : Nat} {s t u : State} {h : RandomSignABI extra s}
    {hq : 1 < Spec.Dsa.decodeBE (randomQBytes s)} {used fuel : Nat}
    (hp : RandomSignStepPost h hq used fuel t) (hm : u.mem = t.mem)
    (hk : Keep [.rax] t u) (hmx : u.mxcsr = t.mxcsr) : RandomSignStepPost h hq used fuel u := by
  obtain ⟨⟨remaining, hr⟩, hs, hc⟩ := hp
  exact ⟨⟨remaining, hr.congr hm hk hmx⟩, by rw [hm]; exact hs, fun hh => (hc hh).congr hm hk hmx⟩

end VG.Proof.Dsa.X86_64

end

/-! A complete signing attempt leaks only its specified sampling and signing markers. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

private theorem cmp_ct : RelCT isa (fun _ _ => True) (.block [.alu .cmp .rax (.imm 1)]) (fun _ _ => True) := by
  exact (two_taint (Φ := fun (_ : Unit) (_ : State) => True) []
    (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)).mono
    (fun _ _ _ => ⟨(), trivial, trivial⟩) (fun _ _ _ => trivial)

private theorem some_of_status {draw : Spec.Dsa.Random.Sample}
    (h : (BitVec.ofNat 64 (Random.sampleStatus draw) == 1) = true) : ∃ k, draw.scalar = some k := by
  cases hc : draw.scalar with
  | some k => exact ⟨k, rfl⟩
  | none =>
    simp only [Random.sampleStatus, hc] at h
    split at h <;> contradiction

private theorem test_one_mx {s : State} :
    WP isa (.block [.alu .cmp .rax (.imm 1)]) s fun t =>
      ((t.mem = s.mem ∧ t.zf = some (s.gpr .rax == 1)) ∧ Keep [.rax] s t) ∧ t.mxcsr = s.mxcsr :=
  WP.mono_mx (by decide) random_sign_test_one (fun _ h hm => ⟨h, hm⟩)

theorem random_sign_attempt_agreement (S : Signer) {s t a b : State}
    {hs : RandomSignABI S.stack s} {ht : RandomSignABI S.stack t}
    {hqs : 1 < Spec.Dsa.decodeBE (randomQBytes s)} {hqt : 1 < Spec.Dsa.decodeBE (randomQBytes t)}
    {used fuel : Nat} (ha : RandomSignRunning hs hqs used (fuel + 1) a)
    (hb : RandomSignRunning ht hqt used (fuel + 1) b)
    (hpub : RandomSignPublicAgree s t) (hbound : fuel + 1 < 2 ^ 64)
    (htrace : (randomSignRemaining (randomInput s) used (fuel + 1)).trace =
      (randomSignRemaining (randomInput t) used (fuel + 1)).trace)
    (hvs : RandomValid S s) (hvt : RandomValid S t) (hsy : SymsAgree [S.nm, S.ns] a b)
    {tsa tsb : List Leak} {u w : State}
    (ea : Exec isa (RandomSign.attempt S.name S.code) a tsa u)
    (eb : Exec isa (RandomSign.attempt S.name S.code) b tsb w) : tsa = tsb := by
  have hdraw := congrArg randomSamplingTrace htrace
  rw [random_sign_trace_draw, random_sign_trace_draw] at hdraw
  obtain ⟨hused, _, hstatus⟩ := random_sign_draw_agree hpub hdraw
  cases ea with
  | seq eas ear => cases ear with
    | seq eac eai =>
      cases eb with
      | seq ebs ebr => cases ebr with
        | seq ebc ebi =>
          have hsample := random_sign_sample_agreement ha hb hpub hdraw eas ebs
          have hcmp := (cmp_ct _ _ _ _ _ _ trivial eac ebc).1
          obtain ⟨haa, _, har, hna⟩ := random_post_of_exec (random_sign_sample ha) eas
          obtain ⟨hba, _, hbr, hnb⟩ := random_post_of_exec (random_sign_sample hb) ebs
          obtain ⟨⟨⟨ham, haz⟩, hka⟩, hmxa⟩ := random_post_of_exec
            test_one_mx eac
          obtain ⟨⟨⟨hbm, hbz⟩, hkb⟩, hmxb⟩ := random_post_of_exec
            test_one_mx ebc
          have har' := har.congr ham hka hmxa
          have hbr' := hbr.congr hbm hkb hmxb
          rw [haa] at haz
          rw [hba] at hbz
          cases eai with
          | iteT hca eata =>
            cases ebi with
            | iteT hcb ebtb =>
              simp only [eval, haz, Option.some.injEq] at hca
              simp only [eval, hbz, Option.some.injEq] at hcb
              obtain ⟨k, hk⟩ := some_of_status hca
              obtain ⟨l, hl⟩ := some_of_status hcb
              have hsucc := random_sign_trace_call htrace hk hl
              have hnoncea := hna k hk
              have hnonceb := hnb l hl
              rw [← ham] at hnoncea
              rw [← hbm] at hnonceb
              rw [← hused] at hbr'
              have hsingle := random_sign_single_agreement S har' hbr' hpub (by omega_using []) hbound
                hnoncea hnonceb hsucc hvs hvt ((hsy.exec eas ebs).exec eac ebc) eata ebtb
              rw [hsample, hcmp, hsingle]
            | iteF hcb _ =>
              simp only [eval, haz, Option.some.injEq, hstatus] at hca
              simp only [eval, hbz, Option.some.injEq] at hcb
              rw [hca] at hcb
              contradiction
          | iteF hca eata =>
            cases ebi with
            | iteT hcb _ =>
              simp only [eval, haz, Option.some.injEq, hstatus] at hca
              simp only [eval, hbz, Option.some.injEq] at hcb
              rw [hca] at hcb
              contradiction
            | iteF _ ebtb =>
              have hnil := (RelCT.block_nil (P := fun _ _ => True) (fun _ _ _ => True.intro)
                _ _ _ _ _ _ trivial eata ebtb).1
              rw [hsample, hcmp, hnil]

end VG.Proof.Dsa.X86_64

end

/-! The outer retry loop reveals the sampling and signing decisions specified by its trace. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

def randomSignStatusTest : Prog isa :=
  .block [.mov .rax (.mem (Random.sp Random.oStatus)), .alu .cmp .rax (.imm 4)]

private theorem status_test {s : State} {B : Addr} {status : BitVec 64}
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B)
    (hv : word s.mem B Random.oStatus = status) :
    WP isa randomSignStatusTest s fun t =>
      (t.zf = some (status == 4) ∧ t.mem = s.mem ∧ Keep [.rax] s t) ∧ t.mxcsr = s.mxcsr :=
  WP.mono_mx (by decide) (random_statusTest_ok hs hsp hv) (fun _ h hm => ⟨h, hm⟩)

private theorem status_ct : RelCT isa (fun s t => s.gpr .rsp = t.gpr .rsp)
    randomSignStatusTest (fun _ _ => True) := by
  refine (two_taint (Φ := fun (B : Addr) s => s.gpr .rsp = B) [.rsp] ?_ (by taint_decide)).mono
    (fun s _ h => ⟨s.gpr .rsp, rfl, h.symm⟩) (fun _ _ _ => trivial)
  intro B s t hs ht r hr
  rw [List.mem_singleton] at hr
  subst r
  exact hs.trans ht.symm

def RandomSignLoopAgree {extra : Nat} {s t : State} (hs : RandomSignABI extra s) (ht : RandomSignABI extra t)
    (hqs : 1 < Spec.Dsa.decodeBE (randomQBytes s)) (hqt : 1 < Spec.Dsa.decodeBE (randomQBytes t))
    (fuel : Nat) (a b : State) : Prop :=
  0 < fuel ∧ fuel ≤ 8 ∧ ∃ used, RandomSignRunning hs hqs used fuel a ∧ RandomSignRunning ht hqt used fuel b ∧
    (randomSignRemaining (randomInput s) used fuel).trace = (randomSignRemaining (randomInput t) used fuel).trace

theorem random_sign_loop_ct (S : Signer) {s t : State}
    {hs : RandomSignABI S.stack s} {ht : RandomSignABI S.stack t}
    {hqs : 1 < Spec.Dsa.decodeBE (randomQBytes s)} {hqt : 1 < Spec.Dsa.decodeBE (randomQBytes t)}
    (hpub : RandomSignPublicAgree s t) (hvs : RandomValid S s) (hvt : RandomValid S t) (fuel : Nat) :
    RelCT isa (fun a b => RandomSignLoopAgree hs ht hqs hqt fuel a b ∧ SymsAgree [S.nm, S.ns] a b)
      (.loop (.seq (RandomSign.attempt S.name S.code) randomSignStatusTest) .e)
      (fun _ _ => True) := by
  refine RelCT.loop (M := isa) (fun n a b => RandomSignLoopAgree hs ht hqs hqt n a b ∧ SymsAgree [S.nm, S.ns] a b)
    ?_ fuel
  intro n a b tsa tsb u w ⟨⟨hf, hn, used, ha, hb, htrace⟩, hsy⟩ ea eb
  cases n with
  | zero => omega
  | succ n =>
    have hdraw := congrArg randomSamplingTrace htrace
    rw [random_sign_trace_draw, random_sign_trace_draw] at hdraw
    obtain ⟨hused, hscalar, hsampleStatus⟩ := random_sign_draw_agree hpub hdraw
    have hstatus := random_sign_attempt_status_agree htrace hscalar hsampleStatus
    cases ea with
    | seq eaa eat =>
      cases eb with
      | seq eba ebt =>
        have hattempt := random_sign_attempt_agreement S ha hb hpub (by omega_using [hn]) htrace hvs hvt hsy eaa eba
        have hpa := random_post_of_exec (random_sign_step S ha (by omega_using []) (by omega_using [hn]) hvs) eaa
        have hpb := random_post_of_exec (random_sign_step S hb (by omega_using []) (by omega_using [hn]) hvt) eba
        obtain ⟨_, hrunA⟩ := hpa.1
        obtain ⟨_, hrunB⟩ := hpb.1
        obtain ⟨_, _, hra⟩ := hrunA.ready
        obtain ⟨_, _, hrb⟩ := hrunB.ready
        have htest := (status_ct _ _ _ _ _ _ (hra.sp.trans (hpub.base.trans hrb.sp.symm)) eat ebt).1
        obtain ⟨⟨hza, hma, hka⟩, hmxa⟩ := random_post_of_exec (status_test hra.scr hra.sp hpa.2.1) eat
        obtain ⟨⟨hzb, hmb, hkb⟩, hmxb⟩ := random_post_of_exec (status_test hrb.scr hrb.sp hpb.2.1) ebt
        have hpa' := hpa.congr hma hka hmxa
        have hpb' := hpb.congr hmb hkb hmxb
        refine ⟨by rw [hattempt, htest], ?_, fun _ => trivial, ?_⟩
        · simp only [eval, hza, hzb, hstatus]
        · intro hc
          have hfour : randomSignAttemptStatus (randomInput s) used (n + 1) = 4 := by
            simp only [eval, hza, Option.some.injEq, beq_iff_eq] at hc
            have hv := congrArg BitVec.toNat hc
            have hh := random_sign_attempt_status_bound (randomInput s) used (n + 1)
            change randomSignAttemptStatus (randomInput s) used (n + 1) % 2 ^ 64 = 4 at hv
            omega_using [hh, hv]
          have hfourB : randomSignAttemptStatus (randomInput t) used (n + 1) = 4 := hstatus.symm.trans hfour
          have hnext := random_sign_attempt_next_trace htrace hfour hfourB
          obtain ⟨hf', _⟩ := random_sign_attempt_continue (by omega_using []) hfour
          have ha' := hpa'.2.2 hfour
          have hb' := hpb'.2.2 hfourB
          simp only [Nat.add_sub_cancel] at ha' hb'
          rw [← hused] at hb' hnext
          exact ⟨n, by omega_using [], ⟨by omega_using [hf'], by omega_using [hn], used + (randomSignDraw (randomInput s) used).used,
            ha', hb', hnext⟩, (hsy.exec eaa eba).exec eat ebt⟩

end VG.Proof.Dsa.X86_64

end

/-! ### `Dsa.X86_64.RandomSignInitCT`, which this module and modules that import it used -/

section

/-! ### `Dsa.X86_64.RandomPrepareCT`, which this module and modules that import it used -/

section

/-! Preparing the sampler leaks public pointers and lengths only. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

structure RandomPreparePublic where
  B : Addr
  Q : Addr
  bytes : List Byte

def RandomPreparePre (p : RandomPreparePublic) (s : State) : Prop :=
  Scr s p.B Random.frameBytes ∧ s.gpr .rsp = p.B ∧
  word s.mem p.B Random.oQ = p.Q ∧ word s.mem p.B Random.oQLen = BitVec.ofNat 64 p.bytes.length ∧
  Src s p.B Random.frameBytes p.Q p.bytes ∧ 0 < p.bytes.length ∧ p.bytes.length < 2 ^ 64

def RandomPrepareRegs (p : RandomPreparePublic) (s : State) : Prop :=
  s.gpr .rsp = p.B ∧ s.gpr .r10 = p.Q ∧ s.gpr .r11 = BitVec.ofNat 64 p.bytes.length ∧
  Src s p.B Random.frameBytes p.Q p.bytes ∧ 0 < p.bytes.length ∧ p.bytes.length < 2 ^ 64

private theorem header_ok {p : RandomPreparePublic} {s : State} (h : RandomPreparePre p s) :
    WP isa (.block (Random.clearNonce ++ ([.mov .r10 (.mem (Random.sp Random.oQ)),
      .mov .r11 (.mem (Random.sp Random.oQLen))] : List Instr))) s (RandomPrepareRegs p) := by
  obtain ⟨hs, hsp, hq, hl, hsrc, hpos, hbound⟩ := h
  rw [WP.block_append_iff]
  refine WP.mono (random_clear_ok hs hsp) fun t ⟨hm, hk⟩ => ?_
  have hts := hs.congr hk.2.2
  have htsp := (hk.gpr (by decide)).trans hsp
  have htq : word t.mem p.B Random.oQ = p.Q := by
    rw [hm, (random_clear_outside _ _).word (by decide) (by decide)]; exact hq
  have htl : word t.mem p.B Random.oQLen = BitVec.ofNat 64 p.bytes.length := by
    rw [hm, (random_clear_outside _ _).word (by decide) (by decide)]; exact hl
  refine WP.mono (WP.keep [.r10, .r11] (Q := fun u => u.mem = t.mem ∧
      u.gpr .r10 = p.Q ∧ u.gpr .r11 = BitVec.ofNat 64 p.bytes.length) (by
    xrun [random_ea_sp, htsp, hts.ld (d := Random.oQ) (by decide),
      hts.ld (d := Random.oQLen) (by decide), htq, htl]) rfl) fun u ⟨⟨hum, hup, hul⟩, hku⟩ => ?_
  refine ⟨(hku.gpr (by decide)).trans htsp, hup, hul, hsrc.congrK ?_ (hk.trans hku), hpos, hbound⟩
  rw [hum, hm]
  exact InScr.of_outside (random_clear_outside _ _) (by decide)

private theorem scan_ct : RelCT isa (Two RandomPrepareRegs) Random.significant (fun _ _ => True) := by
  unfold Random.significant
  refine RelCT.seq (two_piece (Ψ := fun p s => ScanPre ⟨p.B, Random.frameBytes, p.Q, p.bytes⟩ s)
    [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide) ?_) ?_
  · intro p s ⟨_, hp, hl, hsrc, hpos, hbound⟩
    refine WP.mono (WP.keep [.rsi, .rcx] (Q := fun t => t.mem = s.mem ∧
      t.gpr .rsi = p.Q ∧ t.gpr .rcx = BitVec.ofNat 64 p.bytes.length)
      (by xrun [hp, hl]) rfl) fun t ⟨⟨hm, ht1, ht2⟩, hk⟩ => ?_
    exact ⟨ht1, ht2, hsrc.congrK (by rw [hm]; exact InScr.refl _ _ _) hk, hpos, hbound⟩
  · refine RelCT.seq (significant_ct.mono ?_ (fun _ _ _ => trivial)) ?_
    · intro s t ⟨p, hs, ht⟩
      exact ⟨⟨p.B, Random.frameBytes, p.Q, p.bytes⟩, hs, ht⟩
    · exact (two_taint (Φ := fun (_ : Unit) (_ : State) => True) []
        (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)).mono
        (fun _ _ _ => ⟨(), trivial, trivial⟩) (fun _ _ _ => trivial)

theorem random_prepare_ct : RelCT isa (Two RandomPreparePre) Random.prepare (fun _ _ => True) := by
  unfold Random.prepare
  refine RelCT.seq (two_piece (Ψ := RandomPrepareRegs) [.rsp] ?_ (by taint_decide)
    (fun _ _ h => header_ok h)) ?_
  · intro p s t hs ht r hr
    rw [List.mem_singleton] at hr
    subst r
    exact hs.2.1.trans ht.2.1.symm
  · refine RelCT.seq (two_post (Ψ := fun p s => s.gpr .rsp = p.B) scan_ct ?_) ?_
    · intro p s ⟨hsp, hp, hl, hsrc, hpos, hbound⟩
      exact WP.mono (random_significant_ok hp hl hsrc hpos hbound)
        (fun _ ⟨_, _, _, _, hk⟩ => (hk.gpr (by decide)).trans hsp)
    · apply two_taint [.rsp] ?_ (by taint_decide)
      intro p s t hs ht r hr
      rw [List.mem_singleton] at hr
      subst r
      exact hs.trans ht.symm

end VG.Proof.Dsa.X86_64

end

end

/-! Saving arguments and preparing q leaks no private key or random-tape bytes. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

def RandomSignInitPre (p : RandomPreparePublic) (t : State) : Prop :=
  ∃ s extra, RandomSignABI extra s ∧ t = allocState Random.frameBytes s ∧
    p = ⟨randomBase s, s.gpr .rcx + s.gpr .r9, randomQBytes s⟩

private theorem entry_prepare {p : RandomPreparePublic} {t : State} (hp : RandomSignInitPre p t) :
    WP isa (.block RandomSign.entry) t (RandomPreparePre p) := by
  obtain ⟨s, extra, h, rfl, rfl⟩ := hp
  have hsp : (allocState Random.frameBytes s).gpr .rsp = randomBase s := rfl
  refine WP.mono (random_entry_ok (random_alloc_scr h) hsp (random_incoming_read h))
    fun u ⟨hum, hk⟩ => ?_
  have hsaved : RandomSaved s u.mem := by rw [hum]; exact random_saved_entry s
  have hf : InScr (randomBase s) Random.frameBytes (allocState Random.frameBytes s).mem u.mem := by
    rw [hum]; exact InScr.of_outside (random_entry_outside _ _) (by decide)
  have hv (p : Nat × BitVec 64) (hp : p ∈ randomEntryValues (allocState Random.frameBytes s) (randomBase s)) :
      word u.mem (randomBase s) p.1 = p.2 := by
    rw [hum]; exact random_entry_values _ _ p hp
  have hqu : word u.mem (randomBase s) Random.oQ = s.gpr .rcx + s.gpr .r9 :=
    hv (168, s.gpr .rcx + s.gpr .r9) (by simp [randomEntryValues, allocState, State.setReg, State.setFlags])
  have hql : word u.mem (randomBase s) Random.oQLen = BitVec.ofNat 64 (randomQBytes s).length := by
    simpa only [Random.oQLen, random_q_length h, ofNat_toNat64] using
      hsaved (88, stackArg s 0) (by simp [randomSavedValues])
  refine ⟨(random_alloc_scr h).congr hk.2.2, (hk.gpr (by decide)).trans hsp,
    hqu, hql, (random_initial_q h).congrK hf hk, ?_, ?_⟩
  · change 0 < (randomQBytes s).length
    rw [random_q_length h]
    have hl := h.lengths
    unfold Spec.Dsa.lengthsValid at hl
    omega_using [hl]
  · change (randomQBytes s).length < 2 ^ 64
    rw [random_q_length h]
    exact (stackArg s 0).isLt

theorem random_sign_init_ct : RelCT isa (Two RandomSignInitPre)
    (.seq (.block RandomSign.entry) Random.prepare) (fun _ _ => True) := by
  refine RelCT.seq (two_piece (Ψ := RandomPreparePre) [.rsp] ?_ (by taint_decide)
    (fun _ _ h => entry_prepare h)) random_prepare_ct
  intro p s t hs ht r hr
  rw [List.mem_singleton] at hr
  subst r
  obtain ⟨a, _, _, rfl, hpa⟩ := hs
  obtain ⟨b, _, _, rfl, hpb⟩ := ht
  change randomBase a = randomBase b
  exact (congrArg RandomPreparePublic.B hpa).symm.trans (congrArg RandomPreparePublic.B hpb)

end VG.Proof.Dsa.X86_64

end

end

/-! Compose initialization, retries, and publication for valid subgroup moduli. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

theorem random_sign_init_agreement {extra : Nat} {s t : State}
    (hs : RandomSignABI extra s) (ht : RandomSignABI extra t) (hp : RandomSignPublicAgree s t)
    {tsa tsb : List Leak} {u w : State}
    (ea : Exec isa (.seq (.block RandomSign.entry) Random.prepare) (allocState Random.frameBytes s) tsa u)
    (eb : Exec isa (.seq (.block RandomSign.entry) Random.prepare) (allocState Random.frameBytes t) tsb w) : tsa = tsb := by
  have he : (⟨randomBase s, s.gpr .rcx + s.gpr .r9, randomQBytes s⟩ : RandomPreparePublic) =
      ⟨randomBase t, t.gpr .rcx + t.gpr .r9, randomQBytes t⟩ := by
    rw [hp.base, hp.regs .rcx (by decide), hp.regs .r9 (by decide), hp.qbytes]
  exact (random_sign_init_ct _ _ _ _ _ _
    ⟨_, ⟨s, extra, hs, rfl, rfl⟩, t, extra, ht, rfl, he⟩ ea eb).1

theorem random_sign_cmp_zero_ct : RelCT isa (fun _ _ => True) (.block [.alu .cmp .rax (.imm 0)]) (fun _ _ => True) := by
  exact (two_taint (Φ := fun (_ : Unit) (_ : State) => True) []
    (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)).mono
    (fun _ _ _ => ⟨(), trivial, trivial⟩) (fun _ _ _ => trivial)

private theorem test_zero_mx {s : State} :
    WP isa (.block [.alu .cmp .rax (.imm 0)]) s fun t =>
      ((t.mem = s.mem ∧ t.zf = some (s.gpr .rax == 0)) ∧ Keep [.rax] s t) ∧ t.mxcsr = s.mxcsr :=
  WP.mono_mx (by decide) random_sign_test_zero (fun _ h hm => ⟨h, hm⟩)

def randomSignTail (S : Signer) : Prog isa :=
  .seq (.block [.alu .cmp .rax (.imm 0)])
    (.seq (.ite .e (.block [.store (Random.sp Random.oStatus) .rax])
      (.loop (.seq (RandomSign.attempt S.name S.code) randomSignStatusTest) .e)) RandomSign.finish)

private theorem valid_tail (S : Signer) {s t a b : State}
    {hs : RandomSignABI S.stack s} {ht : RandomSignABI S.stack t}
    {hqs : 1 < Spec.Dsa.decodeBE (randomQBytes s)} {hqt : 1 < Spec.Dsa.decodeBE (randomQBytes t)}
    (ha : RandomSignRunning hs hqs 0 8 a) (hb : RandomSignRunning ht hqt 0 8 b)
    (hra : a.gpr .rax = 1) (hrb : b.gpr .rax = 1) (hp : RandomSignPublicAgree s t)
    (htrace : (randomSignRemaining (randomInput s) 0 8).trace = (randomSignRemaining (randomInput t) 0 8).trace)
    (hstatus : (randomSignRemaining (randomInput s) 0 8).status = (randomSignRemaining (randomInput t) 0 8).status)
    (hvs : RandomValid S s) (hvt : RandomValid S t) (hsy : SymsAgree [S.nm, S.ns] a b)
    {tsa tsb : List Leak} {u w : State} (ea : Exec isa (randomSignTail S) a tsa u)
    (eb : Exec isa (randomSignTail S) b tsb w) : tsa = tsb := by
  cases ea with
  | seq eac ear => cases ear with
    | seq eai eaf =>
      cases eb with
      | seq ebc ebr => cases ebr with
        | seq ebi ebf =>
          have hcmp := (random_sign_cmp_zero_ct _ _ _ _ _ _ trivial eac ebc).1
          obtain ⟨⟨⟨ham, haz⟩, hka⟩, hmxa⟩ := random_post_of_exec test_zero_mx eac
          obtain ⟨⟨⟨hbm, hbz⟩, hkb⟩, hmxb⟩ := random_post_of_exec test_zero_mx ebc
          have har := ha.congr ham hka hmxa
          have hbr := hb.congr hbm hkb hmxb
          rw [hra] at haz
          rw [hrb] at hbz
          cases eai with
          | iteT hc _ => simp only [eval, haz] at hc; contradiction
          | iteF _ eal =>
            cases ebi with
            | iteT hc _ => simp only [eval, hbz] at hc; contradiction
            | iteF _ ebl =>
              have hloop := (random_sign_loop_ct S hp hvs hvt 8 _ _ _ _ _ _
                ⟨⟨by decide, by decide, 0, har, hbr, htrace⟩, hsy.exec eac ebc⟩ eal ebl).1
              obtain ⟨⟨_, hrunA⟩, hsta, _⟩ := random_post_of_exec (random_sign_loop_correct S har (by decide) (by decide) hvs) eal
              obtain ⟨⟨_, hrunB⟩, hstb, _⟩ := random_post_of_exec (random_sign_loop_correct S hbr (by decide) (by decide) hvt) ebl
              rw [← hstatus] at hstb
              have hfinish := random_finish_agreement hs ht hrunA.finishPre hrunB.finishPre hp hsta hstb eaf ebf
              rw [hcmp, hloop, hfinish]

theorem random_sign_body_valid_ct (S : Signer) {s t : State}
    (hs : RandomSignABI S.stack s) (ht : RandomSignABI S.stack t) (hp : RandomSignPublicAgree s t)
    (hq : 1 < Spec.Dsa.decodeBE (randomQBytes s))
    (htrace : (randomSignRemaining (randomInput s) 0 8).trace = (randomSignRemaining (randomInput t) 0 8).trace)
    (hstatus : (randomSignRemaining (randomInput s) 0 8).status = (randomSignRemaining (randomInput t) 0 8).status)
    (hvs : RandomValid S s) (hvt : RandomValid S t) (hsy : SymsAgree [S.nm, S.ns] s t)
    {tsa tsb : List Leak} {u w : State}
    (ea : Exec isa (RandomSign.body S.name S.code) (allocState Random.frameBytes s) tsa u)
    (eb : Exec isa (RandomSign.body S.name S.code) (allocState Random.frameBytes t) tsb w) : tsa = tsb := by
  have hqt : 1 < Spec.Dsa.decodeBE (randomQBytes t) := by rw [← hp.qbytes]; exact hq
  cases ea with
  | seq eae ear => cases ear with
    | seq eap eat =>
      cases eb with
      | seq ebe ebr => cases ebr with
        | seq ebp ebt =>
          have hinit := random_sign_init_agreement hs ht hp (.seq eae eap) (.seq ebe ebp)
          obtain ⟨hra, har⟩ := random_post_of_exec (random_sign_init_running hs hq) (.seq eae eap)
          obtain ⟨hrb, hbr⟩ := random_post_of_exec (random_sign_init_running ht hqt) (.seq ebe ebp)
          have htail := valid_tail S har hbr hra hrb hp htrace hstatus hvs hvt
            ((show SymsAgree [S.nm, S.ns] (allocState Random.frameBytes s) (allocState Random.frameBytes t) from hsy).exec
              (.seq eae eap) (.seq ebe ebp)) eat ebt
          rw [← List.append_assoc, ← List.append_assoc, hinit, htail]

end VG.Proof.Dsa.X86_64
