module

public import VerifiedGarbage.Proof.Dsa.RandomSignTraceResult
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignCall
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignPublic
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignRunning
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSingle
import VerifiedGarbage.Proof.Dsa.RandomSignTrace
import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignAttempt
import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSampleCT
import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSingleCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Dsa.RandomSignTrace
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignAttempt
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignCall
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignPublic
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignRunning
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSampleCT
meta import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignSingleCT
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
