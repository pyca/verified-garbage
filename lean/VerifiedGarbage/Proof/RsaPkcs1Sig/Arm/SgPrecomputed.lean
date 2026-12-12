module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.SgBody
public import VerifiedGarbage.Proof.Rsa.Arm.PrivImpl
public import VerifiedGarbage.Proof.Framework.Arm.ViaReg
public import VerifiedGarbage.Proof.Framework.Arm.ViaSlot
public import VerifiedGarbage.Proof.Framework.Arm.SigWrap
import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Mem
import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Slot
import VerifiedGarbage.Proof.Rsa.Arm.ScrubOut
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Rsa.BytesFrame
import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.PrivCall
public import VerifiedGarbage.Proof.Rsa.PreKey
public import VerifiedGarbage.Proof.Framework.Contract

/-! # `vg_rsa_pkcs1_sign_precomputed` on ARMv7

`vg_rsa_pkcs1_sign`'s code calling `vg_rsa_private_checked_precomputed`
with the key's precomputed values `pre` (`code true`, `signCodeP`), by the
address its caller leaves in `r10`, proven with the body's stages (`body_vp`
of `ep s true`): its precondition gives the body's start (`in_of_preP`), its
public data the same public parameters (`ep_eqP`), and a state that meets it
holds a real key (`satisfiablePre`, `Proof/Rsa/PreKey.lean`). The body is the
same code for every implementation, and its wrapper (`Impl.Arm.sigWrap`)
calls it with the implementation's address (`wrapped_verified`).
-/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.Arm.Sg
open VG VG.Arm VG.Impl.RsaPkcs1Sig.Arm.Sign VG.Proof.RsaPkcs1Sig.Arm
open VG.Proof.Rsa.PreKey (keyIn keyMem key_pre_of)

/-! ## A state that meets the contract -/

/-- The stack arguments of `preState`; the key (`keyMem`) has `n` at
`0x2000`, `p` at `0x4200`, `q` at `0x4300` and `pre` at `0x4800`. -/
def preArgs : List Nat := [0x2100, 1, 0, 0x3000, 0, 0x4200, 32, 0x4300, 32, 0x4400, 32, 0x4500, 32, 0x4600, 32, 0xa000, 0x420, 0x4800, 24]

/-- The memory of `preState`: the stack arguments from `0x8000`, and the
key. -/
def preMem (a : Addr) : Byte :=
  let i := a.toNat
  bif Nat.ble 0x8000 i && Nat.blt i 0x804c then
    BitVec.ofNat 8 (preArgs.getD ((i - 0x8000) / 4) 0 / 256 ^ ((i - 0x8000) % 4))
  else bif keyIn i then keyMem a else 0

def preState : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x2000 | .r3 => 64 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem := preMem
  rd := [⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x3000, 0⟩, ⟨0x4200, 32⟩, ⟨0x4300, 32⟩, ⟨0x4400, 32⟩, ⟨0x4500, 32⟩,
    ⟨0x4600, 32⟩, ⟨0x4800, 192⟩, ⟨0x8000, 76⟩]
  wr := [⟨0x1000, 64⟩, ⟨0xA000, 8448⟩]

theorem preState_key : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt preState.mem 0x2000 64)
    (Spec.Rsa.bytesAt preState.mem 0x4200 32) (Spec.Rsa.bytesAt preState.mem 0x4300 32) =
      some (Spec.Rsa.wordsAt preState.mem 0x4800 24) :=
  key_pre_of fun a ha => by
    have hs : (Nat.ble 0x8000 a.toNat && Nat.blt a.toNat 0x804c) = false := by
      simp only [keyIn, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ha
      refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      omega
    show (bif _ then _ else _) = _
    rw [hs, Bool.cond_false, ha, Bool.cond_true]

theorem map_toNat_inj {w : Nat} {a b : List (BitVec w)} (h : a.map (·.toNat) = b.map (·.toNat)) : a = b :=
  (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 h

theorem satisfiablePre : ∃ s, (Spec.RsaPkcs1Sig.signPrecomputedContract abi 4752).pre s := by
  have p5 : BitVec.setWidth 64 (stackArg preState 5) = 0x4200 := by decide
  have p7 : BitVec.setWidth 64 (stackArg preState 7) = 0x4300 := by decide
  have p17 : BitVec.setWidth 64 (stackArg preState 17) = 0x4800 := by decide
  have l6 : (stackArg preState 6).toNat = 32 := by decide
  have l8 : (stackArg preState 8).toNat = 32 := by decide
  have l18 : (stackArg preState 18).toNat = 24 := by decide
  refine ⟨preState, ?_⟩
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, reduceClassify, Loc.val, State.addr]
  sig_and_intros
  rotate_right
  · rw [p5, p7, p17, l6, l8, l18, show BitVec.setWidth 64 (8192 : BitVec 32) = (0x2000 : Addr) by decide,
      show BitVec.toNat (64 : BitVec 32) = 64 by decide]
    exact preState_key
  all_goals first
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (simp only [Spec.Rsa.lenValid]; decide)


/-! ## The entry of `vg_rsa_pkcs1_sign_precomputed` -/

abbrev specP : Contract isa := Spec.RsaPkcs1Sig.signPrecomputedContract abi stackBytes

theorem in_of_preP {s : State} (h : specP.pre s) : In (ep s true) (entered frameBytes s) := by
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, reduceClassify, Loc.val] at h
  sig_split h
  rename_i hsp hsa hrd hwr oN oE oD oP oQ oDP oDQ oQI oS oPre oA nS eS dS pS qS dpS dqS qiS sPre sA kO kN kE kD kP
    kQ kDP kDQ kQI kS kPre kA fO fN fE fD fP fQ fDP fDQ fQI fS fPre kv olk el1 elK pl1 plK ql1 qlK dpl qil dql slK
    prl
  have key := h
  have h4616 : 4664 ≤ s.sp.toNat := hsp
  have r1 : s.gpr .r1 = s.gpr .r3 := BitVec.eq_of_toNat_eq olk
  have a10 : stackArg s 10 = stackArg s 6 := BitVec.eq_of_toNat_eq dpl
  have a14 : stackArg s 14 = stackArg s 6 := BitVec.eq_of_toNat_eq qil
  have a12 : stackArg s 12 = stackArg s 8 := BitVec.eq_of_toNat_eq dql
  rw [olk] at hwr oN oE oD oP oQ oDP oDQ oQI oS oPre oA kO fO
  rw [dpl] at oDP dpS kDP fDP hrd
  rw [qil] at oQI qiS kQI fQI hrd
  rw [dql] at oDQ dqS kDQ fDQ hrd
  have hpush : Frame [FrameStack.belowA s.sp 56] s.mem (entered frameBytes s).mem :=
    FrameStack.pushed_frameA (rs := Impl.RsaPkcs1Sig.Arm.pushRegs) (by show 56 ≤ s.sp.toNat; omega_arith)
  have below : Region.Sub (FrameStack.belowA s.sp 56)
      ⟨State.addr s.sp - BitVec.ofNat 64 4664, 4664⟩ := by
    show Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 56), 56⟩ _
    rw [FrameStack.addr_sub' (by omega_arith)]
    exact Offset.sub_below _ (by omega_arith) (by omega_arith)
  have bytesE {R : Region} (hR : (⟨State.addr s.sp - BitVec.ofNat 64 4664, 4664⟩ : Region).Disjoint R)
      (hl : R.len ≤ 2 ^ 64) : Spec.Rsa.bytesAt (entered frameBytes s).mem R.base R.len =
        Spec.Rsa.bytesAt s.mem R.base R.len :=
    bytesAt_frame hpush (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (hR.sub_left below).symm) hl
  have wordsE {n : Nat} (hR : (⟨State.addr s.sp - BitVec.ofNat 64 4664, 4664⟩ : Region).Disjoint
      ⟨State.addr (stackArg s 17), 8 * n⟩) (hl : 8 * n < 2 ^ 64) :
      Spec.Rsa.wordsAt (entered frameBytes s).mem (State.addr (stackArg s 17)) n =
        Spec.Rsa.wordsAt s.mem (State.addr (stackArg s 17)) n :=
    VG.Proof.Rsa.wordsAt_frame hpush hl (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (hR.sub_left below).symm)
  have kPre' : (⟨State.addr s.sp - BitVec.ofNat 64 4664, 4664⟩ : Region).Disjoint
      ⟨State.addr (stackArg s 17), 8 * (stackArg s 18).toNat⟩ := by rw [Nat.mul_comm]; exact kPre
  have hn := bytesE (R := ⟨State.addr (s.gpr .r2), (s.gpr .r3).toNat⟩) kN (by show (s.gpr .r3).toNat ≤ 2 ^ 64; omega_arith)
  have hp := bytesE (R := ⟨State.addr (stackArg s 5), (stackArg s 6).toNat⟩) kP (by show (stackArg s 6).toNat ≤ 2 ^ 64; omega_arith)
  have hq := bytesE (R := ⟨State.addr (stackArg s 7), (stackArg s 8).toNat⟩) kQ (by show (stackArg s 8).toNat ≤ 2 ^ 64; omega_arith)
  have hw := wordsE kPre' (by omega_arith)
  have le : Spec.Rsa.precomputedWords (s.gpr .r3).toNat ≤ (stackArg s 18).toNat := by
    rw [prl, Spec.Rsa.privatePrecomputedWords]; omega_using []
  constructor
  rotate_left
  · exact kv
  · exact el1
  · exact elK
  · exact pl1
  · exact plK
  · exact ql1
  · exact qlK
  · exact slK
  · exact (stackArg s 4).isLt
  · exact hn
  · have he : Spec.Rsa.bytesAt (entered frameBytes s).mem (State.addr (stackArg s 0)) (stackArg s 1).toNat =
        Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 0)) (stackArg s 1).toNat :=
      bytesE (R := ⟨State.addr (stackArg s 0), (stackArg s 1).toNat⟩) kE (by show (stackArg s 1).toNat ≤ 2 ^ 64; omega_arith)
    exact he
  · exact fun _ => prl
  · intro _
    change Spec.Rsa.privatePrecompute
      (Spec.Rsa.bytesAt (entered frameBytes s).mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat)
      (Spec.Rsa.bytesAt (entered frameBytes s).mem (State.addr (stackArg s 5)) (stackArg s 6).toNat)
      (Spec.Rsa.bytesAt (entered frameBytes s).mem (State.addr (stackArg s 7)) (stackArg s 8).toNat) =
        some (Spec.Rsa.wordsAt (entered frameBytes s).mem (State.addr (stackArg s 17)) (stackArg s 18).toNat)
    rw [hn, hp, hq, hw]
    exact key
  · intro _
    change Spec.Rsa.privatePrecomputedLeak (entered frameBytes s).mem (State.addr (stackArg s 17))
      (s.gpr .r3).toNat = Spec.Rsa.privatePrecomputedLeak s.mem (State.addr (stackArg s 17)) (s.gpr .r3).toNat
    unfold Spec.Rsa.privatePrecomputedLeak
    rw [Proof.Rsa.Arm.wordsAt_take le, Proof.Rsa.Arm.wordsAt_take (m := s.mem) le, hw]
  have lay : (ep s true).lay = layOf frameBytes 76 (ep s true).argv [(ep s true).N, (ep s true).E, (ep s true).DIG,
      (ep s true).PP, (ep s true).QQ, (ep s true).DP, (ep s true).DQ, (ep s true).QI, (ep s true).PRE]
      [(ep s true).OUT, (ep s true).SCR] s 3488 := by
    simp [ep, EP.lay, EP.argv, EP.ro, layOf]
  rw [lay]
  refine ok_entered (by decide) (by decide) rfl hsp hsa hrd hwr ?_ ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [kN, kE, kD, kP, kQ, kDP, kDQ, kQI, kPre, kO, kS, kA]
  · intro w hw r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hw with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [oN, oE, oD, oP, oQ, oDP, oDQ, oQI, oPre, oA, nS.symm, eS.symm, dS.symm, pS.symm, qS.symm, dpS.symm,
      dqS.symm, qiS.symm, sPre, sA]
  · exact List.pairwise_pair.mpr oS
  · intro r hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fN, fE, fD, fP, fQ, fDP, fDQ, fQI, fPre, fO, fS]
  · intro j hj
    rcases (by omega_arith : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rfl
    · simp [regArg, ep, r1]
    · rfl
    · simp [regArg, ep]
  · intro i hi
    have : i < 19 := hi
    rcases (by omega_arith : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ep, a10, a12, a14]


/-! ## The code -/

/-- The code, calling `vg_rsa_private_checked_precomputed` over `v`. -/
abbrev signCodeP (v : Proof.Rsa.Arm.CrtImpl) : Prog isa :=
  code true (privN true v) (privC true v)

theorem specP_sp {s : State} (h : specP.pre s) : stackBytes ≤ s.sp.toNat := by
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, reduceClassify, Loc.val] at h
  exact h.1

theorem entered_stateP {s : State} (h : specP.pre s) :
    S (ep s true) (entered frameBytes s) (entered frameBytes s) :=
  ⟨in_of_preP h, ⟨(in_of_preP h).ok, (in_of_preP h).ok.sp, rfl, rfl, Frame.refl _ _⟩⟩

/-- The body's contract: the shared one, with the private operation's
address in `r10`, and public. -/
abbrev bodySpec (n : String) : Contract isa :=
  Proof.Arm.Contract.reg n .r10 (Spec.RsaPkcs1Sig.signPrecomputedContract (abi.withFns [n]) stackBytes)

theorem ep_layP (s : State) : (ep s true).lay = layOf frameBytes 76 (ep s true).argv [(ep s true).N,
    (ep s true).E, (ep s true).DIG, (ep s true).PP, (ep s true).QQ, (ep s true).DP, (ep s true).DQ,
    (ep s true).QI, (ep s true).PRE] [(ep s true).OUT, (ep s true).SCR] s 3488 := by
  simp [ep, EP.lay, EP.argv, EP.ro, layOf]

theorem entered_kaP {s : State} (hsp : 56 + frameBytes ≤ s.sp.toNat) :
    KA (ep s true) (s.gpr .r10) (entered frameBytes s) := by
  show (entered frameBytes s).mem.readW ((ep s true).lay.fr (frameBytes + 40)) 32 = _
  rw [ep_layP]; exact entered_slot hsp

theorem code_okP (v : Proof.Rsa.Arm.CrtImpl) {s : State} (h' : (bodySpec (Proof.Rsa.Arm.privNameP v)).pre s) :
    WP isa (signCodeP v) s fun t => abiPreserved s t ∧ (bodySpec (Proof.Rsa.Arm.privNameP v)).post s t := by
  have h : specP.pre s := h'.1
  have hs := specP_sp h
  have hin := in_of_preP h
  have st := entered_stateP h
  have hsp : 56 + frameBytes ≤ s.sp.toNat := Nat.le_trans (Nat.le_add_right _ _) hs
  have hF : FrameOk frameBytes := by decide
  have hb := (body_vp (P := ep s true) v (s.syms (Proof.Rsa.Arm.privNameP v))).wp _ _
    ⟨st, (entered_kaP hsp).trans h'.2, rfl⟩
  refine WP.mono (wrap_ok hF (by rw [Nat.add_comm]; exact hsp) (W := (ep s true).lay.W)
    (Q := fun r m => Res (ep s true) (entered frameBytes s) m r) (fun r hr => ?_)
    (WP.mono hb fun u hu => ⟨hu.1.1.2.frame, hu.1.2⟩)
    (hQ := fun _ m₁ m₂ hf hres => by
      have fit := hin.ok.fits (ep s true).OUT (List.mem_append_right _ List.mem_cons_self)
      exact writtenOutcome_frame hf
        (released_apart (F := frameBytes) (A := 76) (C := 3488) (argv := (ep s true).argv)
          (ro := (ep s true).ro) (rw := [(ep s true).OUT, (ep s true).SCR]) hin.ok hsp
          (R := (ep s true).OUT) (Or.inr (by simp)))
        (by change (ep s true).OUT.len ≤ 2 ^ 64; omega_using [fit]) hres)) fun t ⟨abi, res⟩ =>
      ⟨abi, (?_ : specP.post s t)⟩
  · rw [pushRegion_eq (F := frameBytes) (A := 76) (C := 3488) (argv := (ep s true).argv)
      (ro := (ep s true).ro) (rw := [(ep s true).OUT, (ep s true).SCR]) hsp]
    exact hin.ok.push_apart r hr
  · sig_post [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
      Spec.RsaPkcs1Sig.signSig, abi, argRegs, reduceClassify, Loc.val]
    rw [BitVec.setWidth_append_eq_right]
    have ro := fun {R : Region} (hR : R ∈ (ep s true).ro) =>
      entered_ro (F := frameBytes) (A := 76) (C := 3488) (argv := (ep s true).argv)
        (rw := [(ep s true).OUT, (ep s true).SCR]) hin.ok hsp hR
    have hD : digB (ep s true) (entered frameBytes s) = Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 3))
        (stackArg s 4).toNat := ro (R := (ep s true).DIG) (by simp)
    have hP : pB (ep s true) (entered frameBytes s) = Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 5))
        (stackArg s 6).toNat := ro (R := (ep s true).PP) (by simp)
    have hQ : qB (ep s true) (entered frameBytes s) = Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 7))
        (stackArg s 8).toNat := ro (R := (ep s true).QQ) (by simp)
    have hDP : dpB (ep s true) (entered frameBytes s) = Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 9))
        (stackArg s 6).toNat := ro (R := (ep s true).DP) (by simp)
    have hDQ : dqB (ep s true) (entered frameBytes s) = Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 11))
        (stackArg s 8).toNat := ro (R := (ep s true).DQ) (by simp)
    have hQI : qiB (ep s true) (entered frameBytes s) = Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 13))
        (stackArg s 6).toNat := ro (R := (ep s true).QI) (by simp)
    unfold Res at res
    rw [hD, hP, hQ, hDP, hDQ, hQI] at res
    exact res

theorem ep_eqP {s₁ s₂ : State} (hp : specP.pub s₁ s₂) : ep s₁ true = ep s₂ true := by
  sig_pub [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, reduceClassify, Loc.val] at hp
  obtain ⟨hsp, hl, h0, h1, h2, h3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18⟩ := hp
  obtain ⟨hl1, hleak⟩ := List.append_inj hl (by simp [bytesAt_length, h3, a1])
  obtain ⟨hn, he⟩ := List.append_inj (map_toNat_inj hl1) (by simp [bytesAt_length, h3])
  simp only [ep, ↓reduceIte]
  rw [hsp, h0, h2, h3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a13, a15, a16, a17, a18]
  rw [h2, h3] at hn
  rw [a0, a1] at he
  rw [a17, h3] at hleak
  rw [show State.addr (s₂.gpr .r2) = BitVec.setWidth 64 (s₂.gpr .r2) from rfl, hn,
    show State.addr (stackArg s₂ 0) = BitVec.setWidth 64 (stackArg s₂ 0) from rfl, he,
    show State.addr (stackArg s₂ 17) = BitVec.setWidth 64 (stackArg s₂ 17) from rfl, hleak]

theorem code_ctP (v : Proof.Rsa.Arm.CrtImpl) :
    ConstantTime isa (bodySpec (Proof.Rsa.Arm.privNameP v)).pre (bodySpec (Proof.Rsa.Arm.privNameP v)).pub
      (signCodeP v) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁' h₂' hp' e₁ e₂
  have h₁ : specP.pre s₁ := h₁'.1
  have h₂ : specP.pre s₂ := h₂'.1
  have hp : specP.pub s₁ s₂ := (Proof.Arm.SigWrap.pub_withFns hp'.1).1
  have hep := ep_eqP hp
  have hsp : s₁.sp = s₂.sp := by
    sig_pub [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
      Spec.RsaPkcs1Sig.signSig, abi, argRegs, reduceClassify, Loc.val] at hp
    exact hp.1
  have hs₁ : 56 + frameBytes ≤ s₁.sp.toNat := Nat.le_trans (Nat.le_add_right _ _) (specP_sp h₁)
  have hs₂ : 56 + frameBytes ≤ s₂.sp.toNat := Nat.le_trans (Nat.le_add_right _ _) (specP_sp h₂)
  refine (wrap_ct (F := frameBytes) (by decide) (P := fun a b => a = s₁ ∧ b = s₂)
    (fun a b h => by rw [h.1, h.2]; exact hsp)
    (fun a b h => by rw [h.1]; exact Nat.le_trans (Nat.le_add_right _ _) (specP_sp h₁)) ?_
    s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1
  refine (body_vp (P := ep s₁ true) v (s₁.syms (Proof.Rsa.Arm.privNameP v))).ct.mono ?_ fun _ _ _ => trivial
  rintro a b ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  exact ⟨_, _, ⟨entered_stateP h₁, (entered_kaP hs₁).trans h₁'.2, rfl⟩, by
    rw [hep]; exact ⟨entered_stateP h₂, (entered_kaP hs₂).trans (h₂'.2.trans hp'.2.symm), hp'.2.symm⟩⟩

theorem satP (n : String) :
    ∃ s, (Spec.RsaPkcs1Sig.signPrecomputedContract (abi.withFns [n])
      (stackBytes + (8 + Impl.Arm.wrapBytes 19))).pre s :=
  let ⟨s, h⟩ := satisfiablePre; ⟨s, h⟩

/-! ## The wrapper -/

/-- The shared contract's precondition, postcondition and leakage. -/
def sPre (pb : Nat) : Curry (Spec.RsaPkcs1Sig.signPrecomputedSig.words pb) (Mem → Prop) :=
  fun _out outLen n nLen _e eLen _hash _digest _digestLen p pLen q qLen _dp dpLen
      _dq dqLen _qinv qinvLen _scratch scratchLen pre preLen m =>
    Spec.Rsa.lenValid nLen.toNat ∧ outLen.toNat = nLen.toNat ∧
      1 ≤ eLen.toNat ∧ eLen.toNat ≤ nLen.toNat ∧
      1 ≤ pLen.toNat ∧ pLen.toNat < nLen.toNat ∧ 1 ≤ qLen.toNat ∧ qLen.toNat < nLen.toNat ∧
      dpLen.toNat = pLen.toNat ∧ qinvLen.toNat = pLen.toNat ∧ dqLen.toNat = qLen.toNat ∧
      Spec.Rsa.scratchWords nLen.toNat ≤ scratchLen.toNat ∧
      preLen.toNat = Spec.Rsa.privatePrecomputedWords nLen.toNat pLen.toNat qLen.toNat ∧
      Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m p pLen.toNat)
        (Spec.Rsa.bytesAt m q qLen.toNat) = some (Spec.Rsa.wordsAt m pre preLen.toNat)

def sPost (pb : Nat) : Spec.RsaPkcs1Sig.signPrecomputedSig.Post pb :=
  fun out _outLen n nLen e eLen hash digest digestLen p pLen q qLen dp _dpLen dq
      _dqLen qinv _qinvLen _scratch _scratchLen _pre _preLen m m' r =>
    Spec.Rsa.writtenOutcome m' out nLen.toNat r
      (Spec.RsaPkcs1Sig.signId (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m e eLen.toNat)
        (Spec.Rsa.bytesAt m p pLen.toNat) (Spec.Rsa.bytesAt m q qLen.toNat) (Spec.Rsa.bytesAt m dp pLen.toNat)
        (Spec.Rsa.bytesAt m dq qLen.toNat) (Spec.Rsa.bytesAt m qinv pLen.toNat) hash.toNat
        (Spec.Rsa.bytesAt m digest digestLen.toNat))

def sLeak (pb : Nat) : Curry (Spec.RsaPkcs1Sig.signPrecomputedSig.words pb) (Mem → List Nat) :=
  fun _out _outLen n nLen e eLen _hash _digest _digestLen _p _pLen _q _qLen _dp
      _dpLen _dq _dqLen _qinv _qinvLen _scratch _scratchLen pre _preLen m =>
    (Spec.Rsa.bytesAt m n nLen.toNat ++ Spec.Rsa.bytesAt m e eLen.toNat).map (·.toNat) ++
      Spec.Rsa.privatePrecomputedLeak m pre nLen.toNat

theorem sw_le (x : BitVec 64) : (x.setWidth 32).toNat ≤ x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _

/-- What the contract reads of memory, it reads in the buffers, given its
precondition. -/
theorem local_okP : Proof.Arm.SigWrap.SigLocal 32 Spec.RsaPkcs1Sig.signPrecomputedSig (sPre 32) (sPost 32)
    (some (sLeak 32)) where
  lists m m' vs := by
    rw [Proof.Arm.SigWrap.lists_nil _ _ _ _ rfl, Proof.Arm.SigWrap.lists_nil _ _ _ _ rfl]
  descs vs := Proof.Arm.SigWrap.descs_nil _ _ _ rfl
  preIn
    | [o, oL, n, nL, e, eL, _, d, dL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, sc, scL, pr, prL],
        m, m', _, ha, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, List.cons_append,
        List.nil_append, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Elem.size] at hb
      obtain ⟨-, bN, -, -, bP, bQ, -, -, -, -, bPre⟩ := hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at h
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, sPre] at h ⊢
      simp only [agree_bytes bN, agree_bytes bP, agree_bytes bQ, agree_words bPre]
      exact h
  postIn
    | [o, oL, n, nL, e, eL, _, d, dL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, sc, scL, pr, prL],
        m, m', _, _, _, ha, hp, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, List.cons_append,
        List.nil_append, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Elem.size] at hb
      obtain ⟨-, bN, bE, bD, bP, bQ, bDP, bDQ, bQI, -, -⟩ := hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ _ _ at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, sPre, sPost] at hp h ⊢
      obtain ⟨-, -, -, -, -, -, -, -, hdp, hqi, hdq, -⟩ := hp
      have eDP := Proof.Rsa.Arm.Scrub.bytesAt_of (n := (pL.setWidth 32).toNat) bDP (by rw [← hdp]; exact sw_le dpL)
      have eDQ := Proof.Rsa.Arm.Scrub.bytesAt_of (n := (qL.setWidth 32).toNat) bDQ (by rw [← hdq]; exact sw_le dqL)
      have eQI := Proof.Rsa.Arm.Scrub.bytesAt_of (n := (pL.setWidth 32).toNat) bQI (by rw [← hqi]; exact sw_le qiL)
      simp only [agree_bytes bN, agree_bytes bE, agree_bytes bD, agree_bytes bP, agree_bytes bQ, eDP, eDQ, eQI]
      exact h
  postOut
    | [o, oL, n, nL, e, eL, _, d, dL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, sc, scL, pr, prL],
        m, m₁, m₂, r, _, hp, hb, h => by
      have bO : ∀ a, Region.Contains ⟨o, oL.toNat * 1⟩ a 1 → m₁ a = m₂ a :=
        hb _ (by simp [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, Sig.bufs, Elem.size])
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw, sPre, sPost] at hp h ⊢
      have e' := Proof.Rsa.Arm.Scrub.bytesAt_of (n := (nL.setWidth 32).toNat) bO (by rw [← hp.2.1]; exact sw_le oL)
      revert h
      generalize Spec.RsaPkcs1Sig.signId _ _ _ _ _ _ _ _ _ = x
      cases x <;> simp only [Spec.Rsa.writtenOutcome, e'] <;> exact id
  leak f hf
    | [o, oL, n, nL, e, eL, _, d, dL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, sc, scL, pr, prL],
        m, m', _, ha, hp => by
      cases hf
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, List.cons_append,
        List.nil_append, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Elem.size] at hb
      obtain ⟨-, bN, bE, -, -, -, -, -, -, -, bPre⟩ := hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ = _
      change _ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, sPre, sLeak, Spec.Rsa.privatePrecomputedLeak] at hp ⊢
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpl, -⟩ := hp
      have hw := sw_le prL
      have ePre := Proof.Rsa.Arm.Scrub.wordsAt_of (n := Spec.Rsa.precomputedWords (nL.setWidth 32).toNat) bPre
        (by simp only [Spec.Rsa.privatePrecomputedWords] at hpl; omega)
      simp only [agree_bytes bN, agree_bytes bE, ePre]

theorem wrapOkP (n : String) :
    Proof.Arm.SigWrap.WrapOk (abi.withFns [n]) Spec.RsaPkcs1Sig.signPrecomputedSig n (sPre 32) (sPost 32)
      (some (sLeak 32)) 19 stackBytes where
  abi := Proof.Arm.SigWrap.WrapAbi.withFns (List.mem_singleton_self _) _
  loc := local_okP
  all := by
    show (Proof.Arm.SigWrap.widthsOf 32 Spec.RsaPkcs1Sig.signPrecomputedSig).all (fun w => w = 32 ∨ w = 64) = true
    decide
  tk := by
    show Proof.Arm.SigWrap.total (Proof.Arm.SigWrap.widthsOf 32 Spec.RsaPkcs1Sig.signPrecomputedSig) = 4 * 19
    decide
  k0 := by decide
  kb := by decide
  enc := by decide
  st0 := by decide

/-- `vg_rsa_pkcs1_sign_precomputed`, calling `vg_rsa_private_checked_precomputed`
over `v`: the body shared by every `v`, called with the private operation's
address, meets the shared contract with that address public. -/
theorem wrapped_verified (v : Proof.Rsa.Arm.CrtImpl) (hst : FrameStack.armStack (signCodeP v) ≤ stackBytes) :
    Verified target (Impl.Arm.sigWrap 19 (Proof.Rsa.Arm.privNameP v) bodyName (signCodeP v))
      (Spec.RsaPkcs1Sig.signPrecomputedContract (abi.withFns [Proof.Rsa.Arm.privNameP v])
        (stackBytes + (8 + Impl.Arm.wrapBytes 19))) :=
  Proof.Arm.SigWrap.sigWrap_verified (wrapOkP (Proof.Rsa.Arm.privNameP v))
    (fun _ h => let ⟨t, s', he, hq⟩ := code_okP v h; ⟨t, s', he, hq.1, hq.2⟩) (code_ctP v) hst
    (satP (Proof.Rsa.Arm.privNameP v))

end VG.Proof.RsaPkcs1Sig.Arm.Sg
