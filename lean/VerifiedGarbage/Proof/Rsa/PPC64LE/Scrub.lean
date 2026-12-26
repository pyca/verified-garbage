module

public import VerifiedGarbage.Impl.Rsa.PPC64LE.Fn
public import VerifiedGarbage.Impl.Rsa.PPC64LE.RecoverDet
public import VerifiedGarbage.Proof.Bignum.PPC64LE.PreVerified
public import VerifiedGarbage.Proof.Bignum.PPC64LE.PrivPreVerified
public import VerifiedGarbage.Proof.Divstep.TcSBounds
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Rsa.PPC64LE.CvVerified
public import VerifiedGarbage.Proof.Rsa.PPC64LE.IbInverse
public import VerifiedGarbage.Proof.Rsa.PPC64LE.InvLaw
public import VerifiedGarbage.Proof.Rsa.PPC64LE.KcVerified
public import VerifiedGarbage.Proof.Rsa.PPC64LE.RdCT1
public import VerifiedGarbage.Proof.Rsa.PPC64LE.RdCorrect
public import VerifiedGarbage.Proof.Rsa.PPC64LE.Seqs
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Spec.Rsa.PrivatePrecompute
public import VerifiedGarbage.Spec.Rsa.RecoverDet
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
import VerifiedGarbage.Proof.Rsa.Local
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Rsa.PPC64LE.RdCT1
meta import VerifiedGarbage.Proof.Rsa.PPC64LE.RdCorrect

/-!
# `vg_rsa_recover_primes_det` on PPC64LE: constant time, and verified

`rd_ct`: after the entry and the check of `n` (`RdCT1.lean`):
for a valid modulus the loads, `d e`, Appendix C.2 and the stores
(`RecoverDet.valid`) are checked by `taint_decide` on the registers that
hold the pointers, the lengths and `w` (every count is set from `w`, every
choice a masked selection), and whether `n` is valid is public.
`rd_verified`: against the shared contract.
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE.RecDet

open VG VG.PPC64LE VG.PPC64LE.Taint VG.Proof.Mont VG.Proof.Bignum.PPC64LE VG.Proof.Rsa.PPC64LE.Keys
open VG.Proof.Rsa.PPC64LE.Recover
open VG.Impl.Rsa.PPC64LE.RecoverDet (code valid)
open VG.Impl.Rsa.PPC64LE.Recover (fail restore)
open VG.Impl.Rsa.PPC64LE.RecoverDet (det deMinus twos gcd aProduct divA divB square minus4n sqrt factors sB0 sB1)
open VG.Impl.Rsa.PPC64LE.Keys (seqs)

/-- Before the restore. -/
def DD (d : RdD) (u : State) : Prop := ∃ s0, D0 d s0 ∧ RFin s0 u

theorem pins_D4 : Pins D4 [.r21, .r22, .r23, .r24, .r25, .r26, .r27, .r28, .r29, .r30, .r31] := by
  rintro d s₁ s₂ ⟨a, ha, e₁, -⟩ ⟨b, hb, e₂, -⟩ r hr
  exact pins_D2 d s₁ s₂ ⟨a, ha, e₁⟩ ⟨b, hb, e₂⟩ r hr

theorem pins_DD : Pins DD [.r30, .r31] := by
  rintro d s₁ s₂ ⟨a, ha, f₁⟩ ⟨b, hb, f₂⟩ r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [f₁.r30, f₂.r30, ha.k hb]
  · rw [f₁.r31, f₂.r31]; exact ha.arg hb (by decide)

theorem DD_valid [VG.Proof.Rsa.PPC64LE.InvLaw] {d : RdD} {s : State}
    (h : D4 d s ∧ isa.eval (.zero .d .r0) s = some true) : WP isa valid s (DD d) := by
  obtain ⟨⟨s0, hs, e, hv⟩, hc⟩ := h
  rw [eval_zero] at hc
  have hmv := hv.mp (beq_iff_eq.mp (Option.some.inj hc))
  exact WP.mono (valid_ok hs.1 e hmv) fun u ⟨fu, _⟩ => ⟨s0, hs, fu⟩

theorem DD_fail {d : RdD} {s : State} (h : D4 d s ∧ isa.eval (.zero .d .r0) s = some false) :
    WP isa fail s (DD d) := by
  obtain ⟨⟨s0, hs, e, -⟩, -⟩ := h
  exact WP.mono (fail_ok (e.base.fin e.r30) e.args.r21 e.args.r23 e.args.r25) fun u ⟨fu, _⟩ => ⟨s0, hs, fu⟩

/-- The valid branch up to the GCD, which calls the inverse. -/
abbrev preG : Prog isa := seqs [VG.Impl.Rsa.PPC64LE.Recover.loads, VG.Impl.Rsa.PPC64LE.Recover.prod, deMinus, twos, gcd]

/-- And the rest. -/
abbrev restG : Prog isa :=
  seqs [aProduct, divA, divB, square, minus4n, sqrt, factors, VG.Impl.Rsa.PPC64LE.Recover.stores]

theorem flat_valid : valid.flat = preG.flat ++ restG.flat := by
  simp only [valid, det, preG, restG, seqs, Code.flat, List.append_assoc]

/-- After the GCD: the state the rest of the valid branch starts from, whose
pointers the inverse reloads from memory, and the rest then reaches `DD`. -/
def G (d : RdD) (u : State) : Prop :=
  (∃ s0 A V, D0 d s0 ∧ DS s0 false A [(true, 8), (true, 12), (true, 15), (true, 9), (false, 32)] V [sB1, sB0] u) ∧
    WP isa restG u (DD d)

theorem pins_G : Pins G [.r21, .r23, .r25, .r29, .r30, .r31] := by
  rintro d s₁ s₂ ⟨⟨a, A₁, V₁, ha, e₁⟩, -⟩ ⟨⟨b, A₂, V₂, hb, e₂⟩, -⟩ r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e₁.r21, e₂.r21]; exact ha.reg hb (by decide)
  · rw [e₁.r23, e₂.r23]; exact ha.reg hb (by decide)
  · rw [e₁.r25, e₂.r25]; exact ha.reg hb (by decide)
  · rw [e₁.ws.r29, e₂.ws.r29, vw, vw, ha.k hb]
  · rw [e₁.ws.r30, e₂.ws.r30, vw, vw, ha.k hb]
  · rw [e₁.base.r31, e₂.base.r31]; exact ha.arg hb (by decide)

theorem pre_G [VG.Proof.Rsa.PPC64LE.InvLaw] {d : RdD} {s : State}
    (h : D4 d s ∧ isa.eval (.zero .d .r0) s = some true) : WP isa preG s (G d) := by
  obtain ⟨⟨s0, hs, e, hv⟩, hc⟩ := id h
  rw [eval_zero] at hc
  have hmv := hv.mp (beq_iff_eq.mp (Option.some.inj hc))
  exact WP.and (WP.mono (valid_gcd_ok e hmv) fun _ ⟨A, V, h3⟩ => ⟨s0, A, V, hs, h3⟩)
    (Keys.WP.cut flat_valid (DD_valid h))

/-- The valid branch, in two: the pointers pinned again after the GCD. -/
theorem validG_ct [VG.Proof.Rsa.PPC64LE.InvLaw] :
    RelCT isa (Two fun d s => D4 d s ∧ isa.eval (.zero .d .r0) s = some true) valid (Two DD) :=
  Keys.RelCT.cut flat_valid
    (two_post (two_taint _ (fun d s₁ s₂ h₁ h₂ => pins_D4 d s₁ s₂ h₁.1 h₂.1) (by taint_decide)) fun _ _ h => pre_G h)
    (two_post (two_taint _ pins_G (by taint_decide)) fun _ _ h => h.2)

theorem validD_eq {d : RdD} {s₁ s₂ : State} (h₁ : D4 d s₁) (h₂ : D4 d s₂) :
    isa.eval (.zero .d .r0) s₁ = isa.eval (.zero .d .r0) s₂ := by
  obtain ⟨a, ha, -, va⟩ := h₁
  obtain ⟨b, hb, -, vb⟩ := h₂
  rw [eval_zero, eval_zero]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, va, vb, ha.nV hb, ha.k hb]

theorem branchD_ct [VG.Proof.Rsa.PPC64LE.InvLaw] :
    RelCT isa (Two D4) (.ite (.zero .d .r0) valid fail) (Two DD) := by
  refine RelCT.ite (fun s₁ s₂ ⟨d, h₁, h₂, _⟩ => validD_eq h₁ h₂) ?_ ?_
  · exact validG_ct.mono
      (fun s₁ s₂ ⟨⟨d, h₁, h₂, sp⟩, hc⟩ => ⟨d, ⟨h₁, hc⟩, ⟨h₂, (validD_eq h₁ h₂) ▸ hc⟩, sp⟩) fun _ _ h => h
  · exact (two_post (Φ := fun d s => D4 d s ∧ isa.eval (.zero .d .r0) s = some false)
      (two_taint _ (fun d s₁ s₂ h₁ h₂ => pins_D4 d s₁ s₂ h₁.1 h₂.1) (by taint_decide)) fun _ _ h => DD_fail h).mono
      (fun s₁ s₂ ⟨⟨d, h₁, h₂, sp⟩, hc⟩ => ⟨d, ⟨h₁, hc⟩, ⟨h₂, (validD_eq h₁ h₂) ▸ hc⟩, sp⟩) fun _ _ h => h

theorem rd_rel [VG.Proof.Rsa.PPC64LE.InvLaw] : RelCT isa (Two D0) code fun _ _ => True := by
  unfold Impl.Rsa.PPC64LE.RecoverDet.code
  exact RelCT.seq rd_entry_ct (RelCT.seq rd_check_ct (RelCT.seq branchD_ct (two_taint _ pins_DD (by taint_decide))))

theorem rd_ct [VG.Proof.Rsa.PPC64LE.InvLaw] : ConstantTime isa rdP.pre rdP.pub code :=
  RelCT.constantTime (rd_rel.mono (fun s t ⟨hs, ht, hr, hsp, hst, hb⟩ => by
    refine ⟨rdPub s, ⟨hs, rfl⟩, ⟨ht, ?_⟩, hsp⟩
    simp only [rdPub, RdD.mk.injEq]
    exact ⟨(List.map_inj_left.mpr hr).symm, hst.symm, hb.symm⟩) fun _ _ h => h)

/-- `vg_rsa_recover_primes_det`. -/
theorem rd_verified [VG.Proof.Rsa.PPC64LE.InvLaw] :
    Verified target VG.Impl.Rsa.PPC64LE.RecoverDet.code (Spec.Rsa.recoverPrimesDetContract abi) :=
  Verified.of_correct rd_correct rd_ct VG.Proof.Rsa.PPC64LE.Recover.rd_implies

end VG.Proof.Rsa.PPC64LE.RecDet

end

/-!
# RSA's key functions on PPC64LE, without secret residue

`vg_rsa_public_precompute`, `vg_rsa_private_precompute`,
`vg_rsa_crt_values`, `vg_rsa_check_key` and `vg_rsa_recover_primes_det`,
each followed by `Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`).
None has a frame, so the tail only clears the volatile registers each may
write. Their postconditions read the memory on return only within their
outputs (`PPC64LE.Scrub.PostOut`), as on x86-64
(`Proof/Rsa/X86_64/Scrub.lean`) and AArch64 (`Proof/Rsa/AArch64/Scrub.lean`):
the key check not at all, the others the words at `pre`, or the octets at
`p` and `q`, or at `dp`, `dq` and `qinv` (`bytesAt_of`, `wordsAt_of`).

The lemmas before them are those of RSA's other functions on PPC64LE too
(key generation, PKCS #1 v1.5, OAEP and PSS).
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub

/-! ## Reading memory only within the buffers -/

/-- `postOut_of_local`, for a postcondition that reads the memory on return
only within the buffers when the precondition holds, as on x86-64
(`X86_64.Scrub.postOut_of_local_pre`). -/
theorem postOut_of_local_pre {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hl : ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
      Curry.apply (sig.words A.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ r) :
    PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hp hm hr
  simp only [Sig.contract] at hs hp ⊢
  revert hs hp
  cases hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => intro hs; exact hs.elim
  | some vals =>
    intro hs hp
    simp only at hs hp ⊢
    obtain ⟨-, hrd, hwr, -, -, -, hpre⟩ := hs
    have hpre' : Curry.apply (sig.words A.ptrBits) pre (vals s) (A.mem s) := by
      cases hal : A.alignsBufs
      · rw [hal] at hpre; exact hpre
      · rw [hal] at hpre; exact hpre.1
    rw [hA.ret, hA.mem, hA.mem] at hp ⊢
    rw [hA.mem] at hpre'
    rw [hr]
    refine hl (vals s) _ _ _ _ (by rw [hA.argsLen _ _ hargs s, List.length_map]) hpre' (fun b hb a ha => ?_) hp
    have hin : b.1 ∈ s.rd ++ s.wr := by
      cases hw : b.2
      · apply List.mem_append_left; apply hA.rdSub; rw [hrd]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          by simp [hw]⟩, rfl⟩
      · apply List.mem_append_right; rw [← hA.wr, hwr]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          hw⟩, rfl⟩
    exact (hm a ⟨b.1, hin, ha⟩).symm

/-- The byte `k` of a region of more than `k` bytes at `o`. -/
theorem contains_of {o : Addr} {k N : Nat} (hk : k < N) : Region.Contains ⟨o, N⟩ (o + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le k (2 ^ 64)
  omega_using [hk]

/-- The `n` octets at `o` read the memory only within `⟨o, n * 1⟩`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨o, n * 1⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (contains_of (by omega_using [this]))).symm

/-- The `n` words at `o` read the memory only within `⟨o, N⟩`, `n * 8 ≤ N`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n * 8 ≤ N := by omega) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (contains_of (by simp only [Nat.reduceDiv] at ht; omega_using [hN, ht, this]))).symm

theorem written_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} {r : BitVec 32} {v : Option (List Byte)}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (h : Spec.Rsa.written m₁ o n r v) :
    Spec.Rsa.written m₂ o n r v := by
  cases v <;> simpa only [Spec.Rsa.written, e] using h

theorem toNat_sw (x : BitVec 64) : (x.setWidth abi.ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, ScrubAbi.plain.ptrBits]
  exact Nat.mod_eq_of_lt x.isLt

theorem toNat_swC (cs : List (String × List (BitVec 64))) (x : BitVec 64) :
    (x.setWidth (abi.withConsts cs).ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, (ScrubAbi.consts cs).ptrBits]
  exact Nat.mod_eq_of_lt x.isLt

theorem toNat_swT (sig : Sig) (ts : List (String × List FnTable)) (x : BitVec 64) :
    (x.setWidth (abi.withTables sig ts).ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, (ScrubAbi.plain.tables sig ts).ptrBits]
  exact Nat.mod_eq_of_lt x.isLt

/-! ## Postconditions -/

theorem publicPrecomputeOut (stack : Nat) :
    PostOut (Spec.Rsa.publicPrecomputeContract abi stack) (Spec.Rsa.publicPrecomputeSig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [pre, preLen, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Rsa.publicPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = preLen.toNat → Spec.Rsa.wordsAt m₂ pre X = Spec.Rsa.wordsAt m₁ pre X :=
        fun X hX => hX ▸ wordsAt_of hb.1
      rw [e _ (toNat_sw preLen)]
      exact h

theorem privatePrecomputeOut (stack : Nat) :
    PostOut (Spec.Rsa.privatePrecomputeContract abi stack) (Spec.Rsa.privatePrecomputeSig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [pre, preLen, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Rsa.privatePrecomputeSig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e := wordsAt_of (n := (preLen.setWidth abi.ptrBits).toNat) hb.1 (by rw [toNat_sw])
      revert h
      split
      · exact fun h => ⟨h.1, e.trans h.2⟩
      · exact fun h => ⟨h.1, e.trans h.2⟩

theorem crtValuesOut (stack : Nat) :
    PostOut (Spec.Rsa.crtValuesContract abi stack) (Spec.Rsa.crtValuesSig.retBits 64) :=
  postOut_of_local_pre (leak := some _) ScrubAbi.plain fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 16) ?_
      intro dp dpLen dq dqLen qinv qinvLen _ _ _ pLen _ qLen _ _ _ _ hp hb h
      simp only [Spec.Rsa.crtValuesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      obtain ⟨-, -, -, -, -, hdp, hqi, hdq, -⟩ := hp
      have e₁ : ∀ X, X = dpLen.toNat → Spec.Rsa.bytesAt m₂ dp X = Spec.Rsa.bytesAt m₁ dp X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      have e₂ : ∀ X, X = dqLen.toNat → Spec.Rsa.bytesAt m₂ dq X = Spec.Rsa.bytesAt m₁ dq X :=
        fun X hX => hX ▸ bytesAt_of hb.2.1
      have e₃ : ∀ X, X = qinvLen.toNat → Spec.Rsa.bytesAt m₂ qinv X = Spec.Rsa.bytesAt m₁ qinv X :=
        fun X hX => hX ▸ bytesAt_of hb.2.2.1
      revert h
      generalize Option.map _ _ = v
      rw [toNat_sw] at hdp hdq hqi
      have ep := e₁ _ hdp.symm
      have eq := e₂ _ hdq.symm
      have ei := e₃ _ hqi.symm
      cases v <;> simp only [Spec.Rsa.writtenAll, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ep, eq, ei] <;> exact id

theorem checkKeyOut (stack : Nat) :
    PostOut (Spec.Rsa.checkKeyContract abi stack) (Spec.Rsa.checkKeySig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun vs _ _ _ _ hl => by
      revert vs; refine forall_length (n := 18) ?_
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h

theorem recoverPrimesDetOut (stack : Nat) :
    PostOut (Spec.Rsa.recoverPrimesDetContract abi stack) (Spec.Rsa.recoverPrimesDetSig.retBits 64) :=
  postOut_of_local_pre (leak := some _) ScrubAbi.plain fun
    | [p, pLen, q, qLen, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hp, hb, h => by
      simp only [Spec.Rsa.recoverPrimesDetSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      obtain ⟨-, hpl, hql, -⟩ := hp
      have e₁ : ∀ X, X = pLen.toNat → Spec.Rsa.bytesAt m₂ p X = Spec.Rsa.bytesAt m₁ p X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      have e₂ : ∀ X, X = qLen.toNat → Spec.Rsa.bytesAt m₂ q X = Spec.Rsa.bytesAt m₁ q X :=
        fun X hX => hX ▸ bytesAt_of hb.2.1
      revert h
      generalize Option.map _ _ = v
      rw [toNat_sw] at hpl hql
      have ep := e₁ _ hpl.symm
      have eq := e₂ _ hql.symm
      cases v <;> simp only [Spec.Rsa.writtenAll, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ep, eq] <;> exact id

/-! ## The functions as emitted -/

/-- `vg_rsa_public_precompute` as emitted (`Impl.Rsa.PPC64LE.Fn.publicPrecompute`)
meets its contract in constant time and returns without secret residue. -/
theorem publicPrecompute_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Rsa.PPC64LE.Fn.publicPrecompute
      (Spec.Rsa.publicPrecomputeContract PPC64LE.abi) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.publicPrecomputeApi) {
      code := Impl.Bignum.PPC64LE.Precompute.precompute
      verified := Proof.Bignum.PPC64LE.Pre.precompute_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [], []⟩
    (publicPrecomputeOut _)
    (by dsimp only; lit_decide)

/-- `vg_rsa_private_precompute` as emitted
(`Impl.Rsa.PPC64LE.Fn.privatePrecompute`) meets its contract in constant time
and returns without secret residue. -/
theorem privatePrecompute_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Rsa.PPC64LE.Fn.privatePrecompute
      (Spec.Rsa.privatePrecomputeContract PPC64LE.abi 168) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.Rsa.privatePrecompute_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Rsa.privatePrecomputeApi) {
        code := Impl.Bignum.PPC64LE.PrivPre.code
        verified := Proof.Bignum.PPC64LE.PrivPre.pp_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (privatePrecomputeOut _) hs)
    hs Proof.Bignum.PPC64LE.PrivPre.privatePrecomputeArgsSat)
    (by dsimp only; lit_decide)

/-- `vg_rsa_crt_values` as emitted (`Impl.Rsa.PPC64LE.Fn.crtValues`) meets its
contract in constant time and returns without secret residue. -/
theorem crtValues_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Rsa.PPC64LE.Fn.crtValues
      (Spec.Rsa.crtValuesContract PPC64LE.abi 216) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.Rsa.crtValues_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Rsa.crtValuesApi) {
        code := Impl.Rsa.PPC64LE.CrtValues.code
        verified := Proof.Rsa.PPC64LE.CrtValues.cv_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [], []⟩
      (crtValuesOut _) hs)
    hs Proof.Rsa.PPC64LE.CrtValues.crtValuesArgsSat)
    (by dsimp only; lit_decide)

/-- `vg_rsa_check_key` as emitted (`Impl.Rsa.PPC64LE.Fn.checkKey`) meets its
contract in constant time and returns without secret residue. -/
theorem checkKey_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Rsa.PPC64LE.Fn.checkKey
      (Spec.Rsa.checkKeyContract PPC64LE.abi 232) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.Rsa.checkKey_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Rsa.checkKeyApi) {
        code := Impl.Rsa.PPC64LE.CheckKey.code
        verified := Proof.Rsa.PPC64LE.KeyCheck.ck_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [], []⟩
      (checkKeyOut _) hs)
    hs Proof.Rsa.PPC64LE.KeyCheck.checkKeyArgsSat)
    (by dsimp only; lit_decide)

/-- `vg_rsa_recover_primes_det` as emitted
(`Impl.Rsa.PPC64LE.Fn.recoverPrimesDet`) meets its contract in constant time
and returns without secret residue. -/
theorem recoverPrimesDet_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Rsa.PPC64LE.Fn.recoverPrimesDet
      (Spec.Rsa.recoverPrimesDetContract PPC64LE.abi 184) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.Rsa.recoverPrimesDet_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Rsa.recoverPrimesDetApi) {
        code := Impl.Rsa.PPC64LE.RecoverDet.code
        verified := Proof.Rsa.PPC64LE.RecDet.rd_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [], []⟩
      (recoverPrimesDetOut _) hs)
    hs Proof.Rsa.PPC64LE.Recover.recoverPrimesDetArgsSat)
    (by dsimp only; lit_decide)

end VG.Proof.Rsa.PPC64LE.Scrub
