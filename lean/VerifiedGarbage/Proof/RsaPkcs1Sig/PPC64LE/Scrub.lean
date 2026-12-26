module

public import VerifiedGarbage.Impl.RsaPkcs1Sig.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Rsa.PPC64LE.Scrub
public import VerifiedGarbage.Proof.Rsa.PreKey
public import VerifiedGarbage.Proof.RsaPkcs1Sig.PPC64LE.RecoverVerified
public import VerifiedGarbage.Proof.RsaPkcs1Sig.PPC64LE.SignVerified
public import VerifiedGarbage.Proof.RsaPkcs1Sig.PPC64LE.VerifyVerified
public import VerifiedGarbage.Spec.RsaPkcs1Sig.Contract
public import VerifiedGarbage.Spec.RsaPkcs1Sig.Precomputed
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
import VerifiedGarbage.Proof.RsaPkcs1Sig.Local
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.RsaPkcs1Sig.Mem
meta import VerifiedGarbage.Proof.Framework.Contract

/-!
# `vg_rsa_pkcs1_sign_precomputed` on PPC64LE: `Verified`

`codeP`, the code of `vg_rsa_pkcs1_sign` calling
`vg_rsa_private_checked_precomputed` (`codeG true`), against
`Spec.RsaPkcs1Sig.signPrecomputedContract`: its precondition gives
`SPre true` and `PreX` (`sPreP_of`), its public data `dataOf true`
(`pub_dataP`), and the proofs shared with `vg_rsa_pkcs1_sign`
(`codeG_correct`, `codeG_rel`) the rest. A state meeting the precondition
holds a real key (`satP`, `Rsa.PreKey`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.PPC64LE.Sign

open VG VG.PPC64LE VG.Impl.RsaPkcs1Sig.PPC64LE.Sign
open VG.Proof.Rsa.PreKey

theorem stackArgs_fifteen (s : State) :
    List.map (stackArg s) (List.range 15) = [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3,
      stackArg s 4, stackArg s 5, stackArg s 6, stackArg s 7, stackArg s 8, stackArg s 9, stackArg s 10,
      stackArg s 11, stackArg s 12, stackArg s 13, stackArg s 14] := rfl

/-- The precondition, `SPre true` and `PreX`. -/
theorem sPreP_of {s : State} (h : (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pre s) :
    SPre true s ∧ PreX s := by
  have e : stackBytes = 4607 + 1 := rfl
  rw [e] at h
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_fifteen, List.append_eq, List.range, List.range.loop] at h
  sig_split h
  rename_i sp1 sp2 hrd hwr on oe od op oq odp odq oqi os oP oa ns es ds ps qs dps dqs qis sP sa ko kn ke kd kp
    kq kdp kdq kqi ks kP ka _ _ _ _ _ _ _ _ _ _ _ _ wo wn we wd wp wq wdp wdq wqi ws wP h_k1_k2 h4 e1 e2 p1 p2 q1 q2 h6 h10 h8 hs hpl
  have hyp := h
  obtain ⟨k1, k2⟩ := h_k1_k2
  exact ⟨⟨sp1, by simp only [↓reduceIte]; omega_using [sp2], hrd, hwr, on, oe, od, op, oq, odp, odq, oqi, os, oa, ns, es, ds,
    ps, qs, dps, dqs, qis, sa, ko, kn, ke, kd, kp, kq, kdp, kdq, kqi, ks, ka, wo, wn, we, wd, wp, wq, wdp, wdq, wqi,
    ws, k1, k2, h4, e1, e2, p1, p2, q1, q2, h6, h10, h8, hs⟩, ⟨oP, sP, kP, wP, hpl, fun _ => hyp⟩⟩

theorem pub_dataP {s₁ s₂ : State} (h : (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pub s₁ s₂) :
    dataOf true s₁ = dataOf true s₂ := by
  have e : stackBytes = 4607 + 1 := rfl
  rw [e] at h
  sig_pub [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_fifteen, List.append_eq] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  obtain ⟨hsp, hl, h3, h4, h5, h6, h7, h8, h9, h10, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14⟩ := h
  obtain ⟨hne, hlk⟩ := List.append_inj hl (by
    simp only [List.length_map, List.length_append, Proof.RsaPkcs1Sig.bytesAt_length, h6, h8])
  unfold dataOf
  rw [hne, hlk]
  simp only [pubRegs, nArgs, ↓reduceIte, List.map_cons, List.map_nil, stackArgs_fifteen, h3, h4, h5, h6, h7, h8,
    h9, h10, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hsp]

/-- The precomputed contract, its postcondition on the registers and the stack. -/
def fnContractP : Contract isa where
  pre := (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pre
  post := fnPost
  pub := (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pub

theorem codeP_correct (s : State) (hpre : (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pre s) :
    ∃ tr t, Exec isa codeP s tr t ∧ abiPreserved s t ∧ fnPost s t :=
  let ⟨h, X⟩ := sPreP_of hpre
  codeG_correct s h fun _ => X

theorem codeP_ct : ConstantTime isa (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pre
    (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pub codeP :=
  RelCT.constantTime (codeG_rel.mono (fun s _ ⟨hs, ht, hp⟩ =>
    ⟨dataOf true s, ⟨⟨(sPreP_of hs).1, fun _ => (sPreP_of hs).2⟩, rfl⟩,
      ⟨⟨(sPreP_of ht).1, fun _ => (sPreP_of ht).2⟩, (pub_dataP hp).symm⟩, (same_of (pub_dataP hp)).sp⟩)
    fun _ _ h => h)

/-! ## A state meeting the precondition

`n`, `p` and `q` and the precomputed values at `keyMem`'s addresses (`n` of
64 octets at `0x2000`, `p` and `q` of 32 at `0x4200` and `0x4300`, `pre` of
24 words at `0x4800`); `out` at `0x1000`, `e` (one octet) at `0x3000`, a
SHA-256 hash value at `0x4000`, `dp`, `dq` and `qinv` at `0x4400`–`0x4600`,
and the stack arguments at `0x10060`. -/

/-- The stack arguments that are not zero, by their bytes. -/
def argMem (i : Nat) : Byte :=
  if i = 0x10060 then 0x20 else if i = 0x10069 then 0x42 else if i = 0x10070 then 0x20
  else if i = 0x10079 then 0x43 else if i = 0x10080 then 0x20 else if i = 0x10089 then 0x44
  else if i = 0x10090 then 0x20 else if i = 0x10099 then 0x45 else if i = 0x100A0 then 0x20
  else if i = 0x100A9 then 0x46 else if i = 0x100B0 then 0x20 else if i = 0x100BA then 0x02
  else if i = 0x100C0 then 0x20 else if i = 0x100C1 then 0x04 else if i = 0x100C9 then 0x48
  else if i = 0x100D0 then 24 else 0

def satP : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 64 | .r5 => 0x2000 | .r6 => 64 | .r7 => 0x3000 | .r8 => 1
    | .r9 => 3 | .r10 => 0x4000 | _ => 0
  lr := 0
  sp := 0x10000
  mem a := bif keyIn a.toNat then keyMem a else argMem a.toNat
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 1⟩, ⟨0x4000, 32⟩, ⟨0x4200, 32⟩, ⟨0x4300, 32⟩, ⟨0x4400, 32⟩, ⟨0x4500, 32⟩,
    ⟨0x4600, 32⟩, ⟨0x4800, 192⟩, ⟨0x10060, 120⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x20000, 8448⟩]

/-- The stack arguments of `satP`. -/
def satArgs (j : Nat) : BitVec 64 :=
  if j = 0 then 32 else if j = 1 then 0x4200 else if j = 3 then 0x4300 else if j = 5 then 0x4400
  else if j = 7 then 0x4500 else if j = 9 then 0x4600 else if j = 11 then 0x20000 else if j = 12 then 1056
  else if j = 13 then 0x4800 else if j = 14 then 24 else if j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 10 then 32 else 0

theorem satP_args : ∀ j < 15, stackArg satP j = satArgs j := by decide

theorem satP_key {a : Addr} (h : keyIn a.toNat = true) : satP.mem a = keyMem a := by
  show (bif keyIn a.toNat then keyMem a else argMem a.toNat) = keyMem a
  rw [h]
  exact Bool.cond_true

/-- The precondition, from the facts of a state. -/
theorem pre_of_facts {s : State} (hg : s.gpr = satP.gpr) (hsp : s.sp = 0x10000)
    (ha : ∀ j < 15, stackArg s j = satArgs j) (hrd : s.rd = satP.rd) (hwr : s.wr = satP.wr)
    (hk : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt s.mem 0x2000 64) (Spec.Rsa.bytesAt s.mem 0x4200 32)
      (Spec.Rsa.bytesAt s.mem 0x4300 32) = some (Spec.Rsa.wordsAt s.mem 0x4800 24)) :
    (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pre s := by
  have e : stackBytes = 4607 + 1 := rfl
  rw [e]
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_fifteen, List.append_eq, List.range, List.range.loop]
  have hA : ∀ j, stackArgAddr s j = 0x10000 + BitVec.ofNat 64 (32 + 8 * (8 + j)) := fun j => by
    simp only [stackArgAddr, hsp]
  simp only [ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), ha 6 (by decide), ha 7 (by decide), ha 8 (by decide), ha 9 (by decide), ha 10 (by decide),
    ha 11 (by decide), ha 12 (by decide), ha 13 (by decide), ha 14 (by decide), hg, hsp, hrd, hwr, hA, satArgs, satP]
  simp only [Nat.reduceEqDiff, ↓reduceIte, or_self, or_false, false_or]
  sig_and_intros
  all_goals first
    | exact hk
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (simp only [Spec.Rsa.lenValid]; decide)
    | skip

theorem satP_pre : (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes).pre satP :=
  pre_of_facts rfl rfl satP_args rfl rfl (key_pre_of fun _ ha => satP_key ha)

theorem sign_impliesP : fnContractP.Implies (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes) where
  pre := fun _ h => h
  post := by
    sig_implies_post [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
      Spec.RsaPkcs1Sig.signSig, abi, argRegs, fnContractP, fnPost, hashOf, stackArgs_fifteen, List.append_eq]
  pub := fun _ _ _ _ h => h
  sat := ⟨satP, satP_pre⟩

/-- `vg_rsa_pkcs1_sign_precomputed`. -/
theorem codeP_verified : Verified target codeP (Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes) :=
  Verified.of_correct (k := fnContractP) codeP_correct codeP_ct sign_impliesP

end VG.Proof.RsaPkcs1Sig.PPC64LE.Sign

end

/-!
# RSASSA-PKCS1-v1_5 on PPC64LE, without secret residue

`vg_rsa_pkcs1_verify_precomputed`, `vg_rsa_pkcs1_recover_precomputed` and
`vg_rsa_pkcs1_sign_precomputed`, each followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers each may write and zeroes the stack their frames used:
signing keeps the CRT's halves and the encoded message in frames that it
does not wipe itself. Their postconditions read the memory on return only
within `out`: verification not at all, recovery the recovered digest,
signing the signature, given that `out` holds `n_len` bytes, as on x86-64
(`Proof/Rsa/X86_64/Scrub.lean`, `Proof/RsaPkcs1Sig/X86_64/SignPrecomputed.lean`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Proof.Rsa.PPC64LE.Scrub

/-! ## Postconditions -/

theorem verifyPrecomputedOut (stack : Nat) :
    PostOut (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi stack)
      (Spec.RsaPkcs1Sig.verifyPrecomputedSig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem recoverPrecomputedOut (stack : Nat) :
    PostOut (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi stack)
      (Spec.RsaPkcs1Sig.recoverPrecomputedSig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [out, outLen, _, _, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.RsaPkcs1Sig.recoverPrecomputedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e := bytesAt_of hb.1
      exact fun hP H hH => written_of (by rw [toNat_sw]; exact e) (h hP H hH)

theorem signPrecomputedOut (stack : Nat) :
    PostOut (Spec.RsaPkcs1Sig.signPrecomputedContract abi stack)
      (Spec.RsaPkcs1Sig.signPrecomputedSig.retBits 64) :=
  postOut_of_local_pre (leak := some _) ScrubAbi.plain fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 23) ?_
      intro out outLen _ nLen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hb h
      simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, List.cons_append,
        List.nil_append, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      have hol := hp.2.1
      rw [toNat_sw, toNat_sw] at hol
      have e' : Spec.Rsa.bytesAt m₂ out (nLen.setWidth abi.ptrBits).toNat =
          Spec.Rsa.bytesAt m₁ out (nLen.setWidth abi.ptrBits).toNat :=
        e _ (by rw [toNat_sw]; exact hol.symm)
      revert h
      generalize Spec.RsaPkcs1Sig.signId _ _ _ _ _ _ _ _ _ = o
      cases o <;> simp only [Spec.Rsa.writtenOutcome, e'] <;> exact id

/-! ## States meeting the contracts with the stack of the frame (`framedArgs`) -/

theorem verifyArgsSat : ∃ s, (Spec.RsaPkcs1Sig.verifyPrecomputedContract PPC64LE.abi 2424).pre s :=
  ⟨_, pre_stack_grow (ts := []) Proof.RsaPkcs1Sig.PPC64LE.Ver.satPre (by decide) (by decide) (by decide)⟩

theorem recoverArgsSat : ∃ s, (Spec.RsaPkcs1Sig.recoverPrecomputedContract PPC64LE.abi 2424).pre s :=
  ⟨_, pre_stack_grow (ts := []) Proof.RsaPkcs1Sig.PPC64LE.Rec.satPre (by decide) (by decide) (by decide)⟩

theorem signArgsSat : ∃ s, (Spec.RsaPkcs1Sig.signPrecomputedContract PPC64LE.abi 4888).pre s :=
  ⟨_, pre_stack_grow (ts := []) Proof.RsaPkcs1Sig.PPC64LE.Sign.satP_pre (by decide) (by decide) (by decide)⟩

/-! ## The functions as emitted -/

/-- `vg_rsa_pkcs1_verify_precomputed` as emitted
(`Impl.RsaPkcs1Sig.PPC64LE.Fn.verifyPrecomputed`) meets its contract in
constant time and returns without secret residue. -/
theorem verifyPrecomputed_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.RsaPkcs1Sig.PPC64LE.Fn.verifyPrecomputed
      (Spec.RsaPkcs1Sig.verifyPrecomputedContract PPC64LE.abi 2424) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.RsaPkcs1Sig.verifyPrecomputed_local PPC64LE.abi)
    (verifiedScrubbedAll   (api := Spec.RsaPkcs1Sig.verifyPrecomputedApi) {
        code := Impl.RsaPkcs1Sig.PPC64LE.Precomputed.code
        verified := Proof.RsaPkcs1Sig.PPC64LE.Ver.code_verified }
      2224 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (verifyPrecomputedOut _) hs)
    hs verifyArgsSat)
    (by dsimp only; lit_decide)

/-- `vg_rsa_pkcs1_recover_precomputed` as emitted
(`Impl.RsaPkcs1Sig.PPC64LE.Fn.recoverPrecomputed`) meets its contract in
constant time and returns without secret residue. -/
theorem recoverPrecomputed_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.RsaPkcs1Sig.PPC64LE.Fn.recoverPrecomputed
      (Spec.RsaPkcs1Sig.recoverPrecomputedContract PPC64LE.abi 2424) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.RsaPkcs1Sig.recoverPrecomputed_local PPC64LE.abi)
    (verifiedScrubbedAll   (api := Spec.RsaPkcs1Sig.recoverPrecomputedApi) {
        code := Impl.RsaPkcs1Sig.PPC64LE.RecoverPrecomputed.code
        verified := Proof.RsaPkcs1Sig.PPC64LE.Rec.code_verified }
      2224 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (recoverPrecomputedOut _) hs)
    hs recoverArgsSat)
    (by dsimp only; lit_decide)

/-- `vg_rsa_pkcs1_sign_precomputed` as emitted
(`Impl.RsaPkcs1Sig.PPC64LE.Fn.signPrecomputed`) meets its contract in constant
time and returns without secret residue. -/
theorem signPrecomputed_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.RsaPkcs1Sig.PPC64LE.Fn.signPrecomputed
      (Spec.RsaPkcs1Sig.signPrecomputedContract PPC64LE.abi 4888) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.RsaPkcs1Sig.signPrecomputed_local PPC64LE.abi)
    (verifiedScrubbedAll   (api := Spec.RsaPkcs1Sig.signPrecomputedApi) {
        code := Impl.RsaPkcs1Sig.PPC64LE.Sign.codeP
        verified := Proof.RsaPkcs1Sig.PPC64LE.Sign.codeP_verified }
      4608 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (signPrecomputedOut _) hs)
    hs signArgsSat)
    (by dsimp only; lit_decide)

end VG.Proof.RsaPkcs1Sig.PPC64LE.Scrub
