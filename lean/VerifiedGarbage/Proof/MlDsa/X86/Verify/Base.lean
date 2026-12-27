module

public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.NoSp
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Samp
public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Verify
public import VerifiedGarbage.Proof.MlDsa.Verify.Spec
public import VerifiedGarbage.Proof.MlDsa.Verify.Final
public import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
public import VerifiedGarbage.Proof.MlDsa.Verify.Norm
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
public import VerifiedGarbage.Proof.MlDsa.Pack.Coeffs
public import VerifiedGarbage.Proof.MlDsa.Pack.Hint2
public import VerifiedGarbage.Proof.MlDsa.Pack.HintMem
public import VerifiedGarbage.Proof.MlDsa.Verify.Mem
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
import VerifiedGarbage.Proof.MlKem.X86.Pack
import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Call
public import VerifiedGarbage.Proof.MlDsa.Contract
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-! ### `MlDsa.X86.Verify.Prim`, which this module and modules that import it used -/

section

/-!
# ML-DSA on x86 (32-bit): calls of the primitives verification calls

As `KeyGen/Prim.lean`, for the signatures of `vg_mldsa_sample_in_ball`,
`vg_mldsa_use_hint`, `vg_mldsa_bit_unpack`, `vg_mldsa_unpack_t1`,
`vg_mldsa_hint_bit_unpack` and `vg_mldsa_norm_lt` (which may not write its
arguments: `callPR_pieceRO`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.KeyGen (Arg argRegs setArgs callP callPR)
open VG.Spec.MlDsa (Poly)
open VG.Proof.MlDsa (Reduced PolyIs polyAt)

variable {Y : Lay} {lk : State → List Byte} {A B : State → State → Prop}

/-! ## `vg_mldsa_sample_in_ball` -/

theorem ball_piece {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.sampleInBallContract X86.abi stk)
    (da dO L τ aa ao wa wo : Nat) (hb : (L, τ) ∈ Proof.MlDsa.ballParams)
    (hk : (Y.ok ⟨da, dO, L⟩ && Y.okW ⟨aa, ao, 1024⟩ && Y.okW ⟨wa, wo, 2048⟩ && Y.sep ⟨da, dO, L⟩ ⟨aa, ao, 1024⟩ &&
      Y.sep ⟨da, dO, L⟩ ⟨wa, wo, 2048⟩ && Y.sep ⟨aa, ao, 1024⟩ ⟨wa, wo, 2048⟩) = true)
    (hN : 96 ≤ Y.stk) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs Y.sc argRegs [.buf ⟨da, dO, L⟩, .imm L, .imm τ, .buf ⟨aa, ao, 1024⟩, .buf ⟨wa, wo, 2048⟩]))
      ht).isSome = true)
    (hA : ∀ s₀ s, TPre Y s₀ → A s₀ s → Ctx Y s₀ s)
    (hseed : ∀ s₀ s₀' s s', TPre Y s₀ → TPre Y s₀' → TPub Y lk s₀ s₀' → A s₀ s → A s₀' s' →
      Spec.Sha3.bytesAt s.mem (Buf.addr s₀ ⟨da, dO, L⟩) L = Spec.Sha3.bytesAt s'.mem (Buf.addr s₀' ⟨da, dO, L⟩) L)
    (hQ : ∀ s₀ s s', TPre Y s₀ → A s₀ s → Ctx Y s₀ s' →
      Frame (FR s₀ [⟨aa, ao, 1024⟩, ⟨wa, wo, 2048⟩] 80) s.mem s'.mem →
      (s'.gpr .eax = 1 → Reduced s'.mem (Buf.addr s₀ ⟨aa, ao, 1024⟩)) →
      Spec.MlDsa.Outcome (fun b => (Spec.MlDsa.sampleInBall τ b.ball
        (Spec.Sha3.bytesAt s.mem (Buf.addr s₀ ⟨da, dO, L⟩) L)).map Spec.MlDsa.toRq) (s'.gpr .eax)
        (polyAt s'.mem (Buf.addr s₀ ⟨aa, ao, 1024⟩)) → B s₀ s') :
    Piece (TPre Y) (TPub Y lk) A B
      (callPR Y.sc "vg_mldsa_sample_in_ball" c
        [.buf ⟨da, dO, L⟩, .imm L, .imm τ, .buf ⟨aa, ao, 1024⟩, .buf ⟨wa, wo, 2048⟩]) := by
  obtain ⟨⟨K, hK, hv⟩, hst, hsp⟩ := hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨hD, hAw⟩, hW⟩, dDA⟩, dDW⟩, dAW⟩ := hk
  obtain hA₁ := (Lay.okW_iff.mp hAw).1
  obtain hW₁ := (Lay.okW_iff.mp hW).1
  obtain hbnd : L < 2 ^ 32 ∧ τ < 2 ^ 32 := by
    simp only [Proof.MlDsa.ballParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb; omega_using [hb]
  obtain eL : (BitVec.ofNat 32 L).toNat = L := KeyGen.toNat_ofNat32 hbnd.1
  obtain eτ : (BitVec.ofNat 32 τ).toNat = τ := KeyGen.toNat_ofNat32 hbnd.2
  refine callPR_piece _ [⟨da, dO, L⟩] [⟨aa, ao, 1024⟩, ⟨wa, wo, 2048⟩] hv hsp hst (by simp) (by simp)
    (by simp [Arg.ok, hD, hA₁, hW₁, hbnd]) hN (by simp [hD]) (by simp [hAw, hW]) tt hA
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, g₂, post⟩ => ?_)
  · obtain ⟨b₁, b₂, b₃, b₄⟩ := he.buf hp hN (by simp) hD hK
    obtain ⟨f₁, f₂, f₃, f₄⟩ := he.buf hp hN (by simp) hA₁ hK
    obtain ⟨w₁, w₂, w₃, w₄⟩ := he.buf hp hN (by simp) hW₁ hK
    obtain ⟨x₁, x₂⟩ := he.self hp hN (by simp) hK
    obtain ⟨en, hE⟩ := he.espNat hp hN (by simp)
    obtain d₁ := Buf.disj hp hD hA₁ dDA
    obtain d₂ := Buf.disj hp hD hW₁ dDW
    obtain d₃ := Buf.disj hp hA₁ hW₁ dAW
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    obtain a₄ := he.arg 4 (by simp)
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, a₃, a₄, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, eL, eτ] at *
    have := hb
    ent_pre
  · obtain ⟨esp, ags⟩ := call_pubs _ hq (by simp [Arg.ok, hD, hA₁, hW₁, hbnd]) he he'
    obtain hs := hseed s₀ s₀' s s' hp hp' hq ha ha'
    obtain a₀ := he.arg 0 (by simp)
    obtain a₀' := he'.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₁' := he'.arg 1 (by simp)
    rw [← Proof.MlKem.bytesAt_congr (he.mem _ hD), ← Proof.MlKem.bytesAt_congr (he'.mem _ hD)] at hs
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Arg.val] at a₀ a₀' a₁ a₁'
    simp only [Buf.addr, ← a₀, ← a₀'] at hs
    simp only [arg_withRegions]
    refine ⟨esp, ?_, ags 0 (by simp), ags 1 (by simp), ags 2 (by simp), ags 3 (by simp), ags 4 (by simp)⟩
    rw [a₁, a₁', eL, hs]
  · have a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    generalize e = e' at *
    sig_post [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, a₂, a₃, List.getElem_cons_zero, List.getElem_cons_succ, Arg.val, g₂,
      sw_app, eL, eτ] at post
    rw [Proof.MlKem.bytesAt_congr (he.mem _ hD)] at post
    obtain kA := (lostK hp h' (by simp) hN m₂ hA₁)
    exact hQ s₀ s s' hp ha h' fr (fun e => Proof.MlDsa.KeyGen.reduced_congr kA (post.1 e))
      (by rw [Proof.MlDsa.KeyGen.polyAt_congr kA]; exact post.2)

/-! ## `vg_mldsa_use_hint` -/

theorem useHint_piece {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.useHintContract X86.abi stk)
    (ha hao ra ro g oa oo : Nat) (hg : g ∈ Proof.MlDsa.gamma2s)
    (hk : (Y.ok ⟨ha, hao, 1024⟩ && Y.ok ⟨ra, ro, 1024⟩ && Y.okW ⟨oa, oo, 1024⟩ && Y.sep ⟨ha, hao, 1024⟩ ⟨oa, oo, 1024⟩ &&
      Y.sep ⟨ra, ro, 1024⟩ ⟨oa, oo, 1024⟩) = true)
    (hN : 96 ≤ Y.stk) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs Y.sc argRegs [.buf ⟨ha, hao, 1024⟩, .buf ⟨ra, ro, 1024⟩, .imm g, .buf ⟨oa, oo, 1024⟩]))
      ht).isSome = true)
    (hA : ∀ s₀ s, TPre Y s₀ → A s₀ s → Ctx Y s₀ s ∧ Reduced s.mem (Buf.addr s₀ ⟨ra, ro, 1024⟩))
    (hQ : ∀ s₀ s s', TPre Y s₀ → A s₀ s → Ctx Y s₀ s' → Frame (FR s₀ [⟨oa, oo, 1024⟩] 80) s.mem s'.mem →
      Proof.MlDsa.NatPolyIs s'.mem (Buf.addr s₀ ⟨oa, oo, 1024⟩)
        (Vector.zipWith (fun hj rj => (Spec.MlDsa.useHint g hj rj).toNat)
          ((Proof.MlDsa.hintAt s.mem (Buf.addr s₀ ⟨ha, hao, 1024⟩) 1).headD (Vector.replicate Spec.MlDsa.n false))
          (polyAt s.mem (Buf.addr s₀ ⟨ra, ro, 1024⟩))) → B s₀ s') :
    Piece (TPre Y) (TPub Y lk) A B
      (callP Y.sc "vg_mldsa_use_hint" c [.buf ⟨ha, hao, 1024⟩, .buf ⟨ra, ro, 1024⟩, .imm g, .buf ⟨oa, oo, 1024⟩]) := by
  obtain ⟨⟨K, hK, hv⟩, hst, hsp⟩ := hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨hH, hR⟩, hOw⟩, dHO⟩, dRO⟩ := hk
  obtain hO := (Lay.okW_iff.mp hOw).1
  obtain hgb : g < 2 ^ 32 := by
    simp only [Proof.MlDsa.gamma2s, Spec.MlDsa.q, List.mem_cons, List.not_mem_nil, or_false] at hg; omega_using [hg]
  obtain eg : (BitVec.ofNat 32 g).toNat = g := KeyGen.toNat_ofNat32 hgb
  refine callP_piece _ [⟨ha, hao, 1024⟩, ⟨ra, ro, 1024⟩] [⟨oa, oo, 1024⟩] hv hsp hst (by simp) (by simp)
    (by simp [Arg.ok, hH, hR, hO, hgb]) hN (by simp [hH, hR]) (by simp [hOw]) tt (fun s₀ s hp ha => (hA s₀ s hp ha).1)
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, post⟩ => ?_)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := he.buf hp hN (by simp) hH hK
    obtain ⟨r₁, r₂, r₃, r₄⟩ := he.buf hp hN (by simp) hR hK
    obtain ⟨o₁, o₂, o₃, o₄⟩ := he.buf hp hN (by simp) hO hK
    obtain ⟨x₁, x₂⟩ := he.self hp hN (by simp) hK
    obtain ⟨en, hE⟩ := he.espNat hp hN (by simp)
    obtain d₁ := Buf.disj hp hH hO dHO
    obtain d₂ := Buf.disj hp hR hO dRO
    obtain rr := ent_reduced he hR (hA s₀ s hp ha).2
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [Proof.MlDsa.useHintContract, Proof.MlDsa.useHintSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, a₃, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, eg] at *
    have := hg
    ent_pre
  · obtain ⟨esp, ags⟩ := call_pubs _ hq (by simp [Arg.ok, hH, hR, hO, hgb]) he he'
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [Proof.MlDsa.useHintContract, Proof.MlDsa.useHintSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions]
    exact ⟨esp, ags 0 (by simp), ags 1 (by simp), ags 2 (by simp), ags 3 (by simp)⟩
  · have a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    generalize e = e' at *
    sig_post [Proof.MlDsa.useHintContract, Proof.MlDsa.useHintSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, a₂, a₃, List.getElem_cons_zero, List.getElem_cons_succ, Arg.val,
      eg] at post
    rw [ent_polyAt he hR, Proof.MlDsa.Pack.hintAt_congr (fun t ht =>
      Proof.MlDsa.KeyGen.coeffAt_congr (he.mem _ hH) (by simp only [Spec.MlDsa.n]; omega_using [ht]))] at post
    exact hQ s₀ s s' hp ha h' fr ((Proof.MlDsa.KeyGen.natPolyAt_congr (lostK hp h' (by simp) hN m₂ hO)).trans post)

/-! ## `vg_mldsa_bit_unpack`, `vg_mldsa_unpack_t1` -/

theorem bu_piece {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.bitUnpackContract X86.abi stk)
    (va vo L a b fa fo : Nat) (hab : (a, b) ∈ Proof.MlDsa.bitPackParams) (hL : L = 32 * Spec.MlDsa.bitlen (a + b))
    (hk : (Y.ok ⟨va, vo, L⟩ && Y.okW ⟨fa, fo, 1024⟩ && Y.sep ⟨va, vo, L⟩ ⟨fa, fo, 1024⟩) = true)
    (hN : 96 ≤ Y.stk) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs Y.sc argRegs [.buf ⟨va, vo, L⟩, .imm L, .imm a, .imm b, .buf ⟨fa, fo, 1024⟩])) ht).isSome
      = true)
    (hA : ∀ s₀ s, TPre Y s₀ → A s₀ s → Ctx Y s₀ s)
    (hQ : ∀ s₀ s s', TPre Y s₀ → A s₀ s → Ctx Y s₀ s' → Frame (FR s₀ [⟨fa, fo, 1024⟩] 80) s.mem s'.mem →
      PolyIs s'.mem (Buf.addr s₀ ⟨fa, fo, 1024⟩)
        (Spec.MlDsa.toRq (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt s.mem (Buf.addr s₀ ⟨va, vo, L⟩) L) a b)) →
      B s₀ s') :
    Piece (TPre Y) (TPub Y lk) A B
      (callP Y.sc "vg_mldsa_bit_unpack" c [.buf ⟨va, vo, L⟩, .imm L, .imm a, .imm b, .buf ⟨fa, fo, 1024⟩]) := by
  obtain ⟨⟨K, hK, hv⟩, hst, hsp⟩ := hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨hV, hFw⟩, dVF⟩ := hk
  obtain hF := (Lay.okW_iff.mp hFw).1
  obtain ⟨hav, hbv, hL'⟩ := bp_bounds (a, b) hab
  rw [← hL] at hL'
  obtain ea : (BitVec.ofNat 32 a).toNat = a := KeyGen.toNat_ofNat32 hav
  obtain eb : (BitVec.ofNat 32 b).toNat = b := KeyGen.toNat_ofNat32 hbv
  obtain eL : (BitVec.ofNat 32 L).toNat = L := KeyGen.toNat_ofNat32 hL'
  refine callP_piece _ [⟨va, vo, L⟩] [⟨fa, fo, 1024⟩] hv hsp hst (by simp) (by simp)
    (by simp [Arg.ok, hF, hV, hav, hbv, hL']) hN (by simp [hV]) (by simp [hFw]) tt hA
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, post⟩ => ?_)
  · obtain ⟨v₁, v₂, v₃, v₄⟩ := he.buf hp hN (by simp) hV hK
    obtain ⟨f₁, f₂, f₃, f₄⟩ := he.buf hp hN (by simp) hF hK
    obtain ⟨x₁, x₂⟩ := he.self hp hN (by simp) hK
    obtain ⟨en, hE⟩ := he.espNat hp hN (by simp)
    obtain d₁ := Buf.disj hp hV hF dVF
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    obtain a₄ := he.arg 4 (by simp)
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [Proof.MlDsa.bitUnpackContract, Proof.MlDsa.bitUnpackSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, a₃, a₄, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, ea, eb,
      eL] at *
    have := hab
    have := hL
    ent_pre
  · obtain ⟨esp, ags⟩ := call_pubs _ hq (by simp [Arg.ok, hF, hV, hav, hbv, hL']) he he'
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [Proof.MlDsa.bitUnpackContract, Proof.MlDsa.bitUnpackSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    simp only [arg_withRegions]
    exact ⟨esp, ags 0 (by simp), ags 1 (by simp), ags 2 (by simp), ags 3 (by simp), ags 4 (by simp)⟩
  · have a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    obtain a₄ := he.arg 4 (by simp)
    generalize e = e' at *
    sig_post [Proof.MlDsa.bitUnpackContract, Proof.MlDsa.bitUnpackSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, a₂, a₃, a₄, List.getElem_cons_zero, List.getElem_cons_succ, Arg.val,
      ea, eb, eL] at post
    rw [Proof.MlKem.bytesAt_congr (he.mem _ hV)] at post
    exact hQ s₀ s s' hp ha h' fr (Proof.MlDsa.KeyGen.polyIs_congr (lostK hp h' (by simp) hN m₂ hF) post)

theorem t1_piece {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.unpackT1Contract X86.abi stk)
    (va vo fa fo : Nat)
    (hk : (Y.ok ⟨va, vo, 320⟩ && Y.okW ⟨fa, fo, 1024⟩ && Y.sep ⟨va, vo, 320⟩ ⟨fa, fo, 1024⟩) = true)
    (hN : 96 ≤ Y.stk) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs Y.sc argRegs [.buf ⟨va, vo, 320⟩, .buf ⟨fa, fo, 1024⟩])) ht).isSome = true)
    (hA : ∀ s₀ s, TPre Y s₀ → A s₀ s → Ctx Y s₀ s)
    (hQ : ∀ s₀ s s', TPre Y s₀ → A s₀ s → Ctx Y s₀ s' → Frame (FR s₀ [⟨fa, fo, 1024⟩] 80) s.mem s'.mem →
      PolyIs s'.mem (Buf.addr s₀ ⟨fa, fo, 1024⟩)
        ((Spec.MlDsa.simpleBitUnpack (Spec.Sha3.bytesAt s.mem (Buf.addr s₀ ⟨va, vo, 320⟩) 320) Spec.MlDsa.t1Max).map
          fun c => Spec.MlDsa.ofInt (c * 2 ^ Spec.MlDsa.d : Nat)) → B s₀ s') :
    Piece (TPre Y) (TPub Y lk) A B
      (callP Y.sc "vg_mldsa_unpack_t1" c [.buf ⟨va, vo, 320⟩, .buf ⟨fa, fo, 1024⟩]) := by
  obtain ⟨⟨K, hK, hv⟩, hst, hsp⟩ := hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨hV, hFw⟩, dVF⟩ := hk
  obtain hF := (Lay.okW_iff.mp hFw).1
  refine callP_piece _ [⟨va, vo, 320⟩] [⟨fa, fo, 1024⟩] hv hsp hst (by simp) (by simp)
    (by simp [Arg.ok, hF, hV]) hN (by simp [hV]) (by simp [hFw]) tt hA
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, post⟩ => ?_)
  · obtain ⟨v₁, v₂, v₃, v₄⟩ := he.buf hp hN (by simp) hV hK
    obtain ⟨f₁, f₂, f₃, f₄⟩ := he.buf hp hN (by simp) hF hK
    obtain ⟨x₁, x₂⟩ := he.self hp hN (by simp) hK
    obtain ⟨en, hE⟩ := he.espNat hp hN (by simp)
    obtain d₁ := Buf.disj hp hV hF dVF
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [Proof.MlDsa.unpackT1Contract, Proof.MlDsa.unpackT1Sig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at *
    ent_pre
  · obtain ⟨esp, ags⟩ := call_pubs _ hq (by simp [Arg.ok, hF, hV]) he he'
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [Proof.MlDsa.unpackT1Contract, Proof.MlDsa.unpackT1Sig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions]
    exact ⟨esp, ags 0 (by simp), ags 1 (by simp)⟩
  · have a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    generalize e = e' at *
    sig_post [Proof.MlDsa.unpackT1Contract, Proof.MlDsa.unpackT1Sig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, List.getElem_cons_zero, List.getElem_cons_succ, Arg.val] at post
    rw [Proof.MlKem.bytesAt_congr (he.mem _ hV)] at post
    exact hQ s₀ s s' hp ha h' fr (Proof.MlDsa.KeyGen.polyIs_congr (lostK hp h' (by simp) hN m₂ hF) post)

/-! ## `vg_mldsa_hint_bit_unpack` -/

theorem hu_piece {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.hintBitUnpackContract X86.abi stk)
    (ya yo ω k ha ho : Nat) (hwk : (ω, k) ∈ Proof.MlDsa.hintParams)
    (hk : (Y.ok ⟨ya, yo, ω + k⟩ && Y.okW ⟨ha, ho, 256 * k * 4⟩ && Y.sep ⟨ya, yo, ω + k⟩ ⟨ha, ho, 256 * k * 4⟩) = true)
    (hN : 96 ≤ Y.stk) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs Y.sc argRegs [.buf ⟨ya, yo, ω + k⟩, .imm (ω + k), .imm ω, .buf ⟨ha, ho, 256 * k * 4⟩,
        .imm (256 * k)])) ht).isSome = true)
    (hA : ∀ s₀ s, TPre Y s₀ → A s₀ s → Ctx Y s₀ s)
    (hseed : ∀ s₀ s₀' s s', TPre Y s₀ → TPre Y s₀' → TPub Y lk s₀ s₀' → A s₀ s → A s₀' s' →
      Spec.Sha3.bytesAt s.mem (Buf.addr s₀ ⟨ya, yo, ω + k⟩) (ω + k) =
        Spec.Sha3.bytesAt s'.mem (Buf.addr s₀' ⟨ya, yo, ω + k⟩) (ω + k))
    (hQ : ∀ s₀ s s', TPre Y s₀ → A s₀ s → Ctx Y s₀ s' → Frame (FR s₀ [⟨ha, ho, 256 * k * 4⟩] 80) s.mem s'.mem →
      (match Spec.MlDsa.hintBitUnpack ω k (Spec.Sha3.bytesAt s.mem (Buf.addr s₀ ⟨ya, yo, ω + k⟩) (ω + k)) with
        | some hint => s'.gpr .eax = 1 ∧ Proof.MlDsa.HintIs s'.mem (Buf.addr s₀ ⟨ha, ho, 256 * k * 4⟩) k hint
        | none => s'.gpr .eax = 0) → B s₀ s') :
    Piece (TPre Y) (TPub Y lk) A B
      (callPR Y.sc "vg_mldsa_hint_bit_unpack" c [.buf ⟨ya, yo, ω + k⟩, .imm (ω + k), .imm ω,
        .buf ⟨ha, ho, 256 * k * 4⟩, .imm (256 * k)]) := by
  obtain ⟨⟨K, hK, hv⟩, hst, hsp⟩ := hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨hYb, hHw⟩, dYH⟩ := hk
  obtain hH := (Lay.okW_iff.mp hHw).1
  obtain hb : ω + k < 2 ^ 32 ∧ ω < 2 ^ 32 ∧ 256 * k < 2 ^ 32 := by
    simp only [Proof.MlDsa.hintParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hwk; omega_using [hwk]
  obtain e1 : (BitVec.ofNat 32 (ω + k)).toNat = ω + k := KeyGen.toNat_ofNat32 hb.1
  obtain e2 : (BitVec.ofNat 32 ω).toNat = ω := KeyGen.toNat_ofNat32 hb.2.1
  obtain e3 : (BitVec.ofNat 32 (256 * k)).toNat = 256 * k := KeyGen.toNat_ofNat32 hb.2.2
  obtain e4 : ω + k - ω = k := by omega_using []
  refine callPR_piece _ [⟨ya, yo, ω + k⟩] [⟨ha, ho, 256 * k * 4⟩] hv hsp hst (by simp) (by simp)
    (by simp [Arg.ok, hYb, hH, hb]) hN (by simp [hYb]) (by simp [hHw]) tt hA
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, g₂, post⟩ => ?_)
  · obtain ⟨y₁, y₂, y₃, y₄⟩ := he.buf hp hN (by simp) hYb hK
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he.buf hp hN (by simp) hH hK
    obtain ⟨x₁, x₂⟩ := he.self hp hN (by simp) hK
    obtain ⟨en, hE⟩ := he.espNat hp hN (by simp)
    obtain d₁ := Buf.disj hp hYb hH dYH
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    obtain a₄ := he.arg 4 (by simp)
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [Proof.MlDsa.hintBitUnpackContract, Proof.MlDsa.hintBitUnpackSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, a₃, a₄, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, e1, e2, e3,
      e4] at *
    have := hwk
    ent_pre
  · obtain ⟨esp, ags⟩ := call_pubs _ hq (by simp [Arg.ok, hYb, hH, hb]) he he'
    obtain hs := hseed s₀ s₀' s s' hp hp' hq ha ha'
    obtain a₀ := he.arg 0 (by simp)
    obtain a₀' := he'.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₁' := he'.arg 1 (by simp)
    rw [← Proof.MlKem.bytesAt_congr (he.mem _ hYb), ← Proof.MlKem.bytesAt_congr (he'.mem _ hYb)] at hs
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [Proof.MlDsa.hintBitUnpackContract, Proof.MlDsa.hintBitUnpackSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Arg.val] at a₀ a₀' a₁ a₁'
    simp only [Buf.addr, ← a₀, ← a₀'] at hs
    simp only [arg_withRegions]
    refine ⟨esp, ?_, ags 0 (by simp), ags 1 (by simp), ags 2 (by simp), ags 3 (by simp), ags 4 (by simp)⟩
    rw [a₁, a₁', e1, hs]
  · have a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain a₃ := he.arg 3 (by simp)
    obtain a₄ := he.arg 4 (by simp)
    generalize e = e' at *
    sig_post [Proof.MlDsa.hintBitUnpackContract, Proof.MlDsa.hintBitUnpackSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, a₂, a₃, List.getElem_cons_zero, List.getElem_cons_succ, Arg.val, g₂,
      sw_app, e1, e2, e4] at post
    rw [Proof.MlKem.bytesAt_congr (he.mem _ hYb)] at post
    obtain kH := (lostK hp h' (by simp) hN m₂ hH)
    refine hQ s₀ s s' hp ha h' fr ?_
    generalize Spec.MlDsa.hintBitUnpack ω k (Spec.Sha3.bytesAt s.mem (Buf.addr s₀ ⟨ya, yo, ω + k⟩) (ω + k)) = hb
      at post ⊢
    cases hb with
    | none => exact post
    | some hint =>
      exact ⟨post.1, VG.Proof.MlDsa.Verify.hintIs_congr (fun i hi => kH i (by simp only; omega_arith)) post.2⟩

/-! ## `vg_mldsa_norm_lt` -/

theorem normLt_piece {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.normLtContract X86.abi stk)
    (fa fo bd : Nat) (hbd : bd < 2 ^ 32) (hk : Y.ok ⟨fa, fo, 1024⟩ = true)
    (hN : 96 ≤ Y.stk) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi])
      (.block (setArgs Y.sc argRegs [.buf ⟨fa, fo, 1024⟩, .imm bd])) ht).isSome = true)
    (hA : ∀ s₀ s, TPre Y s₀ → A s₀ s → Ctx Y s₀ s ∧ Reduced s.mem (Buf.addr s₀ ⟨fa, fo, 1024⟩))
    (hQ : ∀ s₀ s s', TPre Y s₀ → A s₀ s → Ctx Y s₀ s' → Frame (FR s₀ [] 80) s.mem s'.mem →
      s'.gpr .eax = (if Spec.MlDsa.normRq [polyAt s.mem (Buf.addr s₀ ⟨fa, fo, 1024⟩)] < bd then 1 else 0) →
      B s₀ s') :
    Piece (TPre Y) (TPub Y lk) A B (callPR Y.sc "vg_mldsa_norm_lt" c [.buf ⟨fa, fo, 1024⟩, .imm bd]) := by
  obtain ⟨⟨K, hK, hv⟩, hst, hsp⟩ := hc
  obtain eb : (BitVec.ofNat 32 bd).toNat = bd := KeyGen.toNat_ofNat32 hbd
  refine callPR_pieceRO _ [⟨fa, fo, 1024⟩] [] hv hsp hst (by simp) (by simp)
    (by simp [Arg.ok, hk, hbd]) hN (by simp [hk]) (by simp) tt (fun s₀ s hp ha => (hA s₀ s hp ha).1)
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, g₂, post⟩ => ?_)
  · obtain ⟨f₁, f₂, f₃, f₄⟩ := he.buf hp hN (by simp) hk hK
    obtain ⟨x₁, x₂⟩ := he.self hp hN (by simp) hK
    obtain ⟨en, hE⟩ := he.espNat hp hN (by simp)
    obtain rf := ent_reduced he hk (hA s₀ s hp ha).2
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [Proof.MlDsa.normLtContract, Proof.MlDsa.normLtSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, eb] at *
    ent_pre
  · obtain ⟨esp, ags⟩ := call_pubs _ hq (by simp [Arg.ok, hk, hbd]) he he'
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [Proof.MlDsa.normLtContract, Proof.MlDsa.normLtSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions]
    exact ⟨esp, ags 0 (by simp), ags 1 (by simp)⟩
  · have a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    generalize e = e' at *
    sig_post [Proof.MlDsa.normLtContract, Proof.MlDsa.normLtSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, List.getElem_cons_zero, List.getElem_cons_succ, Arg.val, g₂, sw_app,
      eb] at post
    rw [ent_polyAt he hk] at post
    exact hQ s₀ s s' hp ha h' fr post

/-! ## `vg_mldsa_row_products`

Not trusted: the contract of an internal function, `vg_mldsa_row_products{ℓ}` (`rowProducts`), and a call of it. -/

open VG.Impl.MlDsa.X86.Verify (rowName)
open VG.Spec.MlDsa (Params)

/-- `Σ_{s < j} a[s] z[s]`, from `s = 0`. -/
def rowDot (a z : Nat → Spec.MlDsa.Poly) : Nat → Spec.MlDsa.Poly
  | 0 => Spec.MlDsa.zero
  | j + 1 => Spec.MlDsa.add (rowDot a z j) (Spec.MlDsa.multiplyNTT (a j) (z j))

/-- What it computes from the polynomials `a` of the row and `z`. -/
def rowVal (ℓ : Nat) (a z : Nat → Spec.MlDsa.Poly) : Spec.MlDsa.Poly :=
  Spec.MlDsa.sub (rowDot (fun s => a (s + 1)) z ℓ) (Spec.MlDsa.multiplyNTT (z 7) (a 0))

/-- `vg_mldsa_row_products{ℓ}(w, z, row)`. -/
def rowSig (ℓ : Nat) : Sig where
  params := [("w", .array true .u8 2048), ("z", .array false .u8 8192), ("row", .array false .u8 (1024 * (ℓ + 1)))]

/-- The polynomials it reads are reduced. -/
structure RowIn (ℓ : Nat) (z row : Addr) (m : Mem) : Prop where
  hz : ∀ s < ℓ, Reduced m (z + BitVec.ofNat 64 (1024 * s))
  h7 : Reduced m (z + BitVec.ofNat 64 (1024 * 7))
  hrow : ∀ s ≤ ℓ, Reduced m (row + BitVec.ofNat 64 (1024 * s))

/-- The polynomials from `x`. -/
def polysAt (m : Mem) (x : Addr) (i : Nat) : Spec.MlDsa.Poly := polyAt m (x + BitVec.ofNat 64 (1024 * i))

/-- If the polynomials are reduced, the second of `w` becomes `rowVal` of them, reduced. -/
def rowContract (ℓ : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (rowSig ℓ).contract A
    (pre := fun _w z row m => RowIn ℓ z row m)
    (post := fun w z row m m' _ => PolyIs m' (w + BitVec.ofNat 64 1024) (rowVal ℓ (polysAt m row) (polysAt m z)))
    (writeArgs := true) (stack := stack)

theorem off_congr {m m' : Mem} {x : Addr} {L : Nat} (h : ∀ j < L, m' (x + BitVec.ofNat 64 j) = m (x + BitVec.ofNat 64 j))
    {o len : Nat} (ho : o + len ≤ L) : ∀ i < len, m' (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      m (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega_using [ho, hi])

theorem rowDot_congr {a a' z z' : Nat → Poly} : ∀ {j : Nat}, (∀ s < j, a s = a' s) → (∀ s < j, z s = z' s) →
    rowDot a z j = rowDot a' z' j
  | 0, _, _ => rfl
  | j + 1, ha, hz => by
    rw [rowDot, rowDot, rowDot_congr (fun s hs => ha s (Nat.lt_succ_of_lt hs)) fun s hs => hz s (Nat.lt_succ_of_lt hs),
      ha j (Nat.lt_succ_self j), hz j (Nat.lt_succ_self j)]

theorem rowVal_congr {ℓ : Nat} {a a' z z' : Nat → Poly} (ha : ∀ s ≤ ℓ, a s = a' s) (hz : ∀ s < ℓ, z s = z' s)
    (h7 : z 7 = z' 7) : rowVal ℓ a z = rowVal ℓ a' z' := by
  rw [rowVal, rowVal, rowDot_congr (fun s hs => ha (s + 1) hs) hz, h7, ha 0 (Nat.zero_le _)]

/-- `rowDot` is the sum of verification. -/
theorem rowDot_dotAcc (p : Params) (sg : List Byte) (A : Nat → Nat → Poly) (r : Nat) : ∀ j : Nat,
    rowDot (A r) (Proof.MlDsa.Verify.zHat p sg) j = Proof.MlDsa.Verify.dotAcc p sg A r j
  | 0 => rfl
  | j + 1 => by rw [rowDot, rowDot_dotAcc p sg A r j]; rfl

theorem rowVal_eq (p : Params) (sg : List Byte) (A : Nat → Nat → Poly) (r : Nat) {a z : Nat → Poly} {t c : Poly} {ℓ : Nat}
    (h0 : a 0 = t) (ha : ∀ s < ℓ, a (s + 1) = A r s) (hz : ∀ s < ℓ, z s = Proof.MlDsa.Verify.zHat p sg s) (h7 : z 7 = c) :
    rowVal ℓ a z = Spec.MlDsa.sub (Proof.MlDsa.Verify.dotAcc p sg A r ℓ) (Spec.MlDsa.multiplyNTT c t) := by
  rw [rowVal, rowDot_congr ha hz, rowDot_dotAcc, h0, h7]

theorem rowCall_piece {c : Prog isa} {ℓ : Nat} (hc : Callee c fun stk => rowContract ℓ X86.abi stk) (hl : ℓ ≤ 7)
    (wa wo za zo ra ro : Nat)
    (hk : (Y.okW ⟨wa, wo, 2048⟩ && Y.ok ⟨za, zo, 8192⟩ && Y.ok ⟨ra, ro, 1024 * (ℓ + 1)⟩ &&
      Y.sep ⟨wa, wo, 2048⟩ ⟨za, zo, 8192⟩ && Y.sep ⟨wa, wo, 2048⟩ ⟨ra, ro, 1024 * (ℓ + 1)⟩) = true)
    (hN : 96 ≤ Y.stk) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.taint.check (τr [.esp, .esi]) (.block (setArgs Y.sc argRegs
      [.buf ⟨wa, wo, 2048⟩, .buf ⟨za, zo, 8192⟩, .buf ⟨ra, ro, 1024 * (ℓ + 1)⟩])) ht).isSome = true)
    (hA : ∀ s₀ s, TPre Y s₀ → A s₀ s → Ctx Y s₀ s ∧
      RowIn ℓ (Buf.addr s₀ ⟨za, zo, 8192⟩) (Buf.addr s₀ ⟨ra, ro, 1024 * (ℓ + 1)⟩) s.mem)
    (hQ : ∀ s₀ s s', TPre Y s₀ → A s₀ s → Ctx Y s₀ s' → Frame (FR s₀ [⟨wa, wo, 2048⟩] 80) s.mem s'.mem →
      PolyIs s'.mem (Buf.addr s₀ ⟨wa, wo, 2048⟩ + BitVec.ofNat 64 1024)
        (rowVal ℓ (polysAt s.mem (Buf.addr s₀ ⟨ra, ro, 1024 * (ℓ + 1)⟩)) (polysAt s.mem (Buf.addr s₀ ⟨za, zo, 8192⟩))) →
      B s₀ s') :
    Piece (TPre Y) (TPub Y lk) A B (callP Y.sc (rowName ℓ) c
      [.buf ⟨wa, wo, 2048⟩, .buf ⟨za, zo, 8192⟩, .buf ⟨ra, ro, 1024 * (ℓ + 1)⟩]) := by
  obtain ⟨⟨K, hK, hv⟩, hst, hsp⟩ := hc
  obtain ⟨hWw, hW, hZ, hR, dWZ, dWR⟩ := chk3_iff hk
  refine callP_piece _ [⟨za, zo, 8192⟩, ⟨ra, ro, 1024 * (ℓ + 1)⟩] [⟨wa, wo, 2048⟩] hv hsp hst (by simp) (by simp)
    (by simp [Arg.ok, hW, hZ, hR]) hN (by simp [hZ, hR]) (by simp [hWw]) tt (fun s₀ s hp ha => (hA s₀ s hp ha).1)
    (fun s₀ s e hp ha he => ?_) (fun s₀ s₀' s s' e e' hp hp' hq ha ha' he he' => ?_)
    (fun s₀ s s' hp ha h' fr ⟨e, s₂, he, m₂, post⟩ => ?_)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := he.buf hp hN (by simp) hW hK
    obtain ⟨f₁, f₂, f₃, f₄⟩ := he.buf hp hN (by simp) hZ hK
    obtain ⟨g₁, g₂, g₃, g₄⟩ := he.buf hp hN (by simp) hR hK
    obtain ⟨x₁, x₂⟩ := he.self hp hN (by simp) hK
    obtain ⟨en, hE⟩ := he.espNat hp hN (by simp)
    obtain d₁ := Buf.disj hp hW hZ dWZ
    obtain d₂ := Buf.disj hp hW hR dWR
    obtain ri : RowIn ℓ (Buf.addr s₀ ⟨za, zo, 8192⟩) (Buf.addr s₀ ⟨ra, ro, 1024 * (ℓ + 1)⟩) e.mem := by
      obtain ⟨r₁, r₂, r₃⟩ := (hA s₀ s hp ha).2
      exact ⟨fun s hs => Proof.MlDsa.Verify.reduced_congr (off_congr (he.mem _ hZ) (by show _ ≤ 8192; omega_using [hs, hl])) (r₁ s hs),
        Proof.MlDsa.Verify.reduced_congr (off_congr (he.mem _ hZ) (by show _ ≤ 8192; decide)) r₂,
        fun s hs => Proof.MlDsa.Verify.reduced_congr (off_congr (he.mem _ hR) (by show _ ≤ 1024 * (ℓ + 1); omega_using [hs])) (r₃ s hs)⟩
    have := (E1 s₀).isLt
    obtain a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    have aa := he.argAddr0
    generalize e = e' at *
    sig_pre [rowContract, rowSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions, argAddr_withRegions, a₀, a₁, a₂, aa, List.getElem_cons_zero,
      List.getElem_cons_succ, Arg.val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at *
    ent_pre
  · obtain ⟨esp, ags⟩ := call_pubs _ hq (by simp [Arg.ok, hW, hZ, hR]) he he'
    generalize e = e₁ at *
    generalize e' = e₂ at *
    sig_pub [rowContract, rowSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [arg_withRegions]
    exact ⟨esp, ags 0 (by simp), ags 1 (by simp), ags 2 (by simp)⟩
  · have a₀ := he.arg 0 (by simp)
    obtain a₁ := he.arg 1 (by simp)
    obtain a₂ := he.arg 2 (by simp)
    obtain eV : rowVal ℓ (polysAt e.mem (Buf.addr s₀ ⟨ra, ro, 1024 * (ℓ + 1)⟩)) (polysAt e.mem (Buf.addr s₀ ⟨za, zo, 8192⟩)) =
        rowVal ℓ (polysAt s.mem (Buf.addr s₀ ⟨ra, ro, 1024 * (ℓ + 1)⟩)) (polysAt s.mem (Buf.addr s₀ ⟨za, zo, 8192⟩)) :=
      rowVal_congr (fun i hi => Proof.MlDsa.Verify.polyAt_congr (off_congr (he.mem _ hR) (by show _ ≤ 1024 * (ℓ + 1); omega_using [hi])))
        (fun i hi => Proof.MlDsa.Verify.polyAt_congr (off_congr (he.mem _ hZ) (by show _ ≤ 8192; omega_using [hi, hl])))
        (Proof.MlDsa.Verify.polyAt_congr (off_congr (he.mem _ hZ) (by show _ ≤ 8192; decide)))
    generalize e = e' at *
    sig_post [rowContract, rowSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at post
    simp only [arg_withRegions, a₀, a₁, a₂, List.getElem_cons_zero, List.getElem_cons_succ, Arg.val] at post
    rw [eV] at post
    exact hQ s₀ s s' hp ha h' fr (Proof.MlDsa.Verify.polyIs_congr
      (off_congr (lostK hp h' (by simp) hN m₂ hW) (by show _ ≤ 2048; decide)) post)

end VG.Proof.MlDsa.X86.Verify

end

end

/-!
# ML-DSA verification on x86 (32-bit): the setting

Verification is proven for any implementations of the primitives it calls that
are verified against their contracts (`PrimsOk`), as key generation
(`Proof/MlDsa/X86/KeyGen/`): the contract's precondition gives the layout of
the arguments (`YV p g`: `pk`, a matrix key if `g` is 1, `mu`, `sig` and `scratch`, and 96 bytes of stack;
`pre_of`), and its public data the pointers and the inputs, as bytes (`lkV`,
`pub_of`). What the proof uses of a parameter set is `VFacts`; `layv` proves
the checks of buffers against the layout.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Spec.MlDsa (Params matrixKeyBytes matrixKeyRows verifyScratchWords mlDsa44 mlDsa65 mlDsa87)
open VG.Spec.Sha3 (bytesAt)

/-- Verified implementations of the primitives verification calls. -/
structure PrimsOk (P : Prims) : Prop where
  ntt : Callee P.ntt (fun stk => Proof.MlDsa.nttContract X86.abi stk)
  invNtt : Callee P.invNtt (fun stk => Proof.MlDsa.nttInvContract X86.abi stk)
  row : ∀ ℓ ∈ [4, 5, 7], Callee (P.row ℓ) (fun stk => rowContract ℓ X86.abi stk)
  rejNtt : Callee P.rejNtt (fun stk => Proof.MlDsa.rejNTTContract X86.abi stk)
  ball : Callee P.ball (fun stk => Proof.MlDsa.sampleInBallContract X86.abi stk)
  useHint : Callee P.useHint (fun stk => Proof.MlDsa.useHintContract X86.abi stk)
  simpleBitPack : Callee P.simpleBitPack (fun stk => Proof.MlDsa.simpleBitPackContract X86.abi stk)
  bitUnpack : Callee P.bitUnpack (fun stk => Proof.MlDsa.bitUnpackContract X86.abi stk)
  unpackT1 : Callee P.unpackT1 (fun stk => Proof.MlDsa.unpackT1Contract X86.abi stk)
  hintUnpack : Callee P.hintUnpack (fun stk => Proof.MlDsa.hintBitUnpackContract X86.abi stk)
  normLt : Callee P.normLt (fun stk => Proof.MlDsa.normLtContract X86.abi stk)

/-! ## The parameter sets -/

/-- What the proof uses of a parameter set. -/
structure VFacts (p : Params) : Prop where
  k : 1 ≤ p.k ∧ p.k ≤ 8
  l : 1 ≤ p.ℓ ∧ p.ℓ ≤ 7
  kl : 4 ≤ p.k * p.ℓ ∧ p.k * p.ℓ ≤ 56
  ct : 32 ≤ p.ctildeLen ∧ p.ctildeLen ≤ 64
  lz : 576 ≤ lenZ p ∧ lenZ p ≤ 640
  w1 : 128 ≤ w1Len p ∧ 512 ≤ p.k * w1Len p ∧ p.k * w1Len p ≤ 1024
  scr : 8192 + 1024 * (20 + p.ℓ) ≤ verifyScratchWords p * 8
  ls : p.ℓ ∈ [4, 5, 7]
  pk : p.pkLen = 32 + 320 * p.k
  sig : p.sigLen = p.ctildeLen + lenZ p * p.ℓ + p.ω + p.k
  sw : verifyScratchWords p = 128 * (p.k + p.ℓ + 37)
  om : p.ω ≤ 80
  hint : (p.ω, p.k) ∈ Proof.MlDsa.hintParams
  ball : (p.ctildeLen, p.τ) ∈ Proof.MlDsa.ballParams
  g1 : p.γ₁ ∈ Proof.MlDsa.Verify.gamma1s
  bp : (p.γ₁ - 1, p.γ₁) ∈ Proof.MlDsa.bitPackParams ∧ lenZ p = 32 * Spec.MlDsa.bitlen (p.γ₁ - 1 + p.γ₁)
  beta : 0 < p.γ₁ - p.β ∧ p.γ₁ - p.β < 2 ^ 32
  g2 : p.γ₂ ∈ Proof.MlDsa.gamma2s
  sbp : w1Max p ∈ Proof.MlDsa.simpleBitPackBounds ∧ w1Len p = 32 * Spec.MlDsa.bitlen (w1Max p)
  /-- Which parameter set: a check about one can be decided for each (`lvd`). -/
  mem : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87

theorem vfacts {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : VFacts p := by
  have hm := hp
  rcases hp with rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, hm⟩

/-! ## The layout -/

/-- The size of `pk`: an encoded key, or, for `g = 1`, a matrix key. -/
def keyLen (p : Params) (g : Nat) : Nat := if g = 0 then p.pkLen else matrixKeyBytes p p.pkLen

theorem keyLen_ge (p : Params) (g : Nat) : p.pkLen ≤ keyLen p g := by
  have := Proof.MlDsa.MatrixKey.len_le p p.pkLen
  unfold keyLen; split
  · exact Nat.le_refl _
  · omega_using [this]

/-- What the proof uses of a parameter set and of the size of the key. -/
structure GFacts (p : Params) (g : Nat) : Prop extends VFacts p where
  key : g < 2

/-- The size of `scratch`: with a matrix key (`g = 1`), whose rows are read in place, without the polynomials of a row. -/
def scLen (p : Params) (g : Nat) : Nat := 8192 + 1024 * (if g = 0 then 20 + p.ℓ else 19)

theorem scLen_ge {p : Params} {g l : Nat} (h : l ≤ 8192 + 1024 * 19 ∨ g = 0 ∧ l ≤ 8192 + 1024 * (20 + p.ℓ)) :
    l ≤ scLen p g := by
  unfold scLen; split <;> omega

/-- `pk`, `mu` and `sig` (read), `scratch` (written); 96 bytes of stack. -/
def YV (p : Params) (g : Nat) : Lay :=
  ⟨[(keyLen p g, false), (64, false), (p.sigLen, false), (scLen p g, true)], 3, 96⟩

theorem YV_sc (p : Params) (g : Nat) : (YV p g).sc = vS := rfl
theorem YV_stk (p : Params) (g : Nat) : (YV p g).stk = 96 := rfl
theorem stkV {p : Params} {g : Nat} {N : Nat} (h : N + 16 ≤ 96) : N + 16 ≤ (YV p g).stk := h
theorem YV_n (p : Params) (g : Nat) : (YV p g).n = 4 := rfl
theorem YV_alen0 (p : Params) (g : Nat) : (YV p g).alen 0 = keyLen p g := rfl
theorem YV_alen1 (p : Params) (g : Nat) : (YV p g).alen 1 = 64 := rfl
theorem YV_alen2 (p : Params) (g : Nat) : (YV p g).alen 2 = p.sigLen := rfl
theorem YV_alen3 (p : Params) (g : Nat) : (YV p g).alen 3 = scLen p g := rfl
theorem YV_awr0 (p : Params) (g : Nat) : (YV p g).awr 0 = false := rfl
theorem YV_awr1 (p : Params) (g : Nat) : (YV p g).awr 1 = false := rfl
theorem YV_awr2 (p : Params) (g : Nat) : (YV p g).awr 2 = false := rfl
theorem YV_awr3 (p : Params) (g : Nat) : (YV p g).awr 3 = true := rfl

/-! ### Checks of buffers, as arithmetic -/

/-- The result, a word of `scratch`. -/
abbrev accB (Y : Lay) : Buf := ⟨Y.sc, oACC, 4⟩

theorem okS {p : Params} {g : Nat} {o l : Nat} (h₁ : 0 < l) (h₂ : o + l ≤ 8192 + 1024 * 19 ∨ g = 0 ∧ o + l ≤ 8192 + 1024 * (20 + p.ℓ)) :
    (YV p g).ok ⟨3, o, l⟩ = true := Lay.ok_iff.mpr ⟨show 3 < 4 by decide, h₁, scLen_ge h₂⟩

theorem okWS {p : Params} {g : Nat} {o l : Nat} (h₁ : 0 < l) (h₂ : o + l ≤ 8192 + 1024 * 19 ∨ g = 0 ∧ o + l ≤ 8192 + 1024 * (20 + p.ℓ)) :
    (YV p g).okW ⟨3, o, l⟩ = true := Lay.okW_iff.mpr ⟨okS h₁ h₂, rfl⟩

theorem okPk {p : Params} {g : Nat} {o l : Nat} (h₁ : 0 < l) (h₂ : o + l ≤ p.pkLen) : (YV p g).ok ⟨0, o, l⟩ = true :=
  Lay.ok_iff.mpr ⟨show 0 < 4 by decide, h₁, Nat.le_trans h₂ (keyLen_ge p g)⟩

theorem okMu {p : Params} {g : Nat} {o l : Nat} (h₁ : 0 < l) (h₂ : o + l ≤ 64) : (YV p g).ok ⟨1, o, l⟩ = true :=
  Lay.ok_iff.mpr ⟨show 1 < 4 by decide, h₁, h₂⟩

theorem okSig {p : Params} {g : Nat} {o l : Nat} (h₁ : 0 < l) (h₂ : o + l ≤ p.sigLen) : (YV p g).ok ⟨2, o, l⟩ = true :=
  Lay.ok_iff.mpr ⟨show 2 < 4 by decide, h₁, h₂⟩

theorem sepS {p : Params} {g : Nat} {o₁ l₁ o₂ l₂ : Nat} (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) :
    (YV p g).sep ⟨3, o₁, l₁⟩ ⟨3, o₂, l₂⟩ = true := by
  unfold Lay.sep
  simp only [ite_true, Bool.or_eq_true, decide_eq_true_eq]
  exact h

theorem sepRS {p : Params} {g : Nat} {a o₁ l₁ o₂ l₂ : Nat} (ha : a < 3) : (YV p g).sep ⟨a, o₁, l₁⟩ ⟨3, o₂, l₂⟩ = true := by
  unfold Lay.sep
  rw [ite_eq_right_iff.mpr fun h => absurd h (show a ≠ 3 by omega_using [ha])]
  exact Bool.or_eq_true_iff.mpr (.inr rfl)

theorem sepSR {p : Params} {g : Nat} {a o₁ l₁ o₂ l₂ : Nat} (ha : a < 3) : (YV p g).sep ⟨3, o₁, l₁⟩ ⟨a, o₂, l₂⟩ = true := by
  unfold Lay.sep
  rw [ite_eq_right_iff.mpr fun h => absurd h (show 3 ≠ a by omega_using [ha])]
  exact Bool.or_eq_true_iff.mpr (.inl rfl)

theorem apart_nil' {Y : Lay} {b : Buf} (h : Y.ok b = true) : Y.apart b [] = true := by
  simp [Lay.apart, h]

theorem apart_cons' {Y : Lay} {b c : Buf} {bs : List Buf} (h₁ : Y.apart b bs = true) (h₂ : Y.ok c = true)
    (h₃ : Y.sep b c = true) : Y.apart b (c :: bs) = true := by
  simp only [Lay.apart, List.all_cons, Bool.and_eq_true] at h₁ ⊢
  exact ⟨h₁.1, ⟨h₂, h₃⟩, h₁.2⟩

/-- Rows of `z` in the signature, and of `w₁` in `scratch`. -/
theorem mul_row {a i n : Nat} (hi : i < n) : a * i + a ≤ a * n := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi

-- Select layout rules by the outer form; the full tactic retains its original fallback.
open Lean Elab Tactic in
elab "lv_step" : tactic => withMainContext do
  let some (_, lhs, _) := (← getMainTarget).eq? | throwError "not a layout equality"
  match lhs.getAppFn.constName? with
  | some ``VG.Proof.MlKem.X86.Top.Lay.apart =>
    evalTactic (← `(tactic| first
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.apart_cons'
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.apart_nil'))
  | some ``VG.Proof.MlKem.X86.Top.Lay.okW =>
    evalTactic (← `(tactic| with_reducible apply VG.Proof.MlDsa.X86.Verify.okWS))
  | some ``VG.Proof.MlKem.X86.Top.Lay.ok =>
    evalTactic (← `(tactic| first
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.okS
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.okPk
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.okMu
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.okSig))
  | some ``VG.Proof.MlKem.X86.Top.Lay.sep =>
    evalTactic (← `(tactic| first
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.sepS
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.sepRS
      | with_reducible apply VG.Proof.MlDsa.X86.Verify.sepSR))
  | _ => throwError "not a layout check"

syntax "lv_core " term:max " using " tactic : tactic
macro_rules
  | `(tactic| lv_core $hF using $step:tactic) => do
    let steps ← `(tacticSeq| $step:tactic)
    `(tactic| (
      try simp only [Bool.and_eq_true, VG.Proof.MlDsa.X86.Verify.accB, VG.Proof.MlDsa.X86.Verify.YV_sc,
        VG.Proof.MlDsa.X86.KeyGen.chk3]
      try and_intros
      repeat' ($steps)
      all_goals (
        have := ($hF).k; have := ($hF).l; have := ($hF).ct; have := ($hF).om; have := ($hF).lz
        have := ($hF).w1; have := ($hF).scr; have := ($hF).pk; have := ($hF).sig
        try simp only [VG.Impl.MlDsa.X86.Verify.oP, VG.Impl.MlDsa.X86.Verify.oSB, VG.Impl.MlDsa.X86.Verify.oB,
          VG.Impl.MlDsa.X86.Verify.oCT, VG.Impl.MlDsa.X86.Verify.oACC, VG.Impl.MlDsa.X86.Verify.oSS,
          VG.Impl.MlDsa.X86.Verify.oHint]
        omega_arith)))

/-- A check about the layout that mentions no variable but the parameter set and
bounded indices, decided for each parameter set (`decide_at`): cheaper than
`lv`, which unfolds it into arithmetic on the parameters for `omega`, unless
there are many indices to try. -/
tactic_template "lvd" : tactic => `(tactic| (
      have hkey := (‹VG.Proof.MlDsa.X86.Verify.GFacts _ _›).key
      have hmem := (‹VG.Proof.MlDsa.X86.Verify.GFacts _ _›).mem; decide_at hmem))

/-- Proves checks of buffers against the layout (`ok`, `okW`, `sep`, `apart`),
from arithmetic on their offsets closed by `omega`, with the facts of the
parameter set `hF` and those in the context. -/
tactic_template "lv " hF:term:max : tactic => `(tactic| first
      | lv_core $hF using lv_step
      | lv_core $hF using (first
        | with_reducible apply VG.Proof.MlDsa.X86.Verify.apart_cons'
        | with_reducible apply VG.Proof.MlDsa.X86.Verify.apart_nil'
        | with_reducible apply VG.Proof.MlDsa.X86.Verify.okWS | with_reducible apply VG.Proof.MlDsa.X86.Verify.okS
        | with_reducible apply VG.Proof.MlDsa.X86.Verify.okPk | with_reducible apply VG.Proof.MlDsa.X86.Verify.okMu
        | with_reducible apply VG.Proof.MlDsa.X86.Verify.okSig
        | with_reducible apply VG.Proof.MlDsa.X86.Verify.sepS
        | with_reducible apply VG.Proof.MlDsa.X86.Verify.sepRS
        | with_reducible apply VG.Proof.MlDsa.X86.Verify.sepSR))

/-! ## The inputs -/

section
variable (p : Params) (s₀ : State)

abbrev vPk : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen
abbrev vMu : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64
abbrev vSig : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨2, 0, p.sigLen⟩) p.sigLen

/-- What verification may leak, its inputs. -/
def lkV : List Byte := vPk p s₀ ++ vMu s₀ ++ vSig p s₀

/-- Whether `Â` is given, if `m` is the memory on entry: the word `KEYS` of `scratch` is not 0. -/
def keysAt (m : Mem) (scratch : Addr) : Byte :=
  if m.readW (scratch + BitVec.ofNat 64 oKEYS) 32 = 0 then 0 else 1

/-- What the core may leak: whether `Â` is given, and the inputs. -/
def lkC : List Byte := keysAt s₀.mem ((arg s₀ 3).setWidth 64) :: lkV p s₀

/-- The result so far. -/
abbrev accV (s : State) : BitVec 32 := s.mem.readW (Buf.addr s₀ (sb oACC 4)) 32

end

/-- A piece of verification. -/
abbrev VP (p : Params) (g : Nat) := Piece (TPre (YV p g)) (TPub (YV p g) (lkC p))

theorem inputs_pub {p : Params} {g : Nat} {s₀ s₀' : State} (hq : TPub (YV p g) (lkC p) s₀ s₀') :
    vPk p s₀ = vPk p s₀' ∧ vMu s₀ = vMu s₀' ∧ vSig p s₀ = vSig p s₀' := by
  have h := (List.cons.inj hq.2.2).2
  simp only [lkV] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [Proof.MlKem.bytesAt_length])
  obtain ⟨h₃, h₄⟩ := List.append_inj h₁ (by simp [Proof.MlKem.bytesAt_length])
  exact ⟨h₃, h₄, h₂⟩

/-! ## The contract of `vg_mldsa*_verify_core`

Not trusted: the contract of the internal function that `vg_mldsa*_verify`
and `vg_mldsa*_verify_prepared` share. It is `verifyContract`, with a shorter
`scratch`, shorter still for `g = 1`, which is with a matrix key for `pk`, that
has the rows of `t̂₁` and `Â`: the word `KEYS` of `scratch` says so (`AIn`). -/

/-- The word `KEYS` of `scratch` is 0, or, for `g = 1`, it is not and `pk` is a matrix key with the rows of `t̂₁` and `Â`. -/
def AIn (p : Params) (g : Nat) (m : Mem) (scratch key : Addr) (pk : List Byte) : Prop :=
  g = 0 ∧ m.readW (scratch + BitVec.ofNat 64 oKEYS) 32 = 0 ∨
  g = 1 ∧ m.readW (scratch + BitVec.ofNat 64 oKEYS) 32 ≠ 0 ∧ ∃ A : Nat → Nat → Spec.MlDsa.Poly, ∀ r < p.k,
    PolyIs m (key + BitVec.ofNat 64 (matrixKeyRows p.pkLen) + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r)))
      (Proof.MlDsa.Verify.t1Hat pk r) ∧ ∀ s < p.ℓ,
    Spec.MlDsa.rejNTTPoly Spec.MlDsa.maxBounds.rejNTT (Proof.MlDsa.Verify.aSeed pk r s) = some (A r s) ∧
      PolyIs m (key + BitVec.ofNat 64 (matrixKeyRows p.pkLen) + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 1 + s))) (A r s)

theorem scWords (p : Params) (g : Nat) : 128 * (if g = 0 then 28 + p.ℓ else 27) * 8 = scLen p g := by
  unfold scLen; split <;> omega

/-- `vg_mldsa*_verify_core(pk, mu, sig, scratch) -> u32`. -/
def verifyCoreSig (p : Params) (g : Nat) : Sig where
  params := [("pk", .array false .u8 (keyLen p g)), ("mu", .array false .u8 64),
    ("sig", .array false .u8 p.sigLen), ("scratch", .array true .u64 (128 * (if g = 0 then 28 + p.ℓ else 27)))]
  ret := some .u32

/-- `verifyContract`, with for `g = 1` `t̂₁` and `Â` in `pk`. -/
def verifyCoreContract (p : Params) (g : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (verifyCoreSig p g).contract A
    (pre := fun pk _mu _sig scratch m => AIn p g m scratch pk (bytesAt m pk p.pkLen))
    (post := fun pk mu sig _scratch m _m' r =>
      let v := fun b => Spec.MlDsa.verifyMu p b (bytesAt m pk p.pkLen) (bytesAt m mu 64) (bytesAt m sig p.sigLen)
      (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v Spec.MlDsa.minBounds ≠ some true))
    (writeArgs := true) (stack := stack)
    (leak := some fun pk mu sig scratch m =>
      Spec.MlDsa.leakBytes (keysAt m scratch :: bytesAt m pk p.pkLen ++ bytesAt m mu 64 ++ bytesAt m sig p.sigLen))

theorem pre_of {p : Params} {g : Nat} {s₀ : State} (h : (verifyCoreContract p g X86.abi 96).pre s₀) :
    TPre (YV p g) s₀ ∧
      AIn p g s₀.mem ((arg s₀ 3).setWidth 64) ((arg s₀ 0).setWidth 64) (bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.pkLen) := by
  sig_pre [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, d0s, d0g, d1s, d1g, d2s, d2g, dsg, r0, r1, r2, r3, rg,
    s0, s1, s2, s3, sg, f0, f1, f2, f3, kp⟩ := h
  have hs : (⟨(E0 s₀).setWidth 64 - 96#64, 96⟩ : Region) = below (E0 s₀) 96 := by
    simp only [below]; rw [Taint.sub_setWidth h1]
  rw [hs] at s0 s1 s2 s3 sg
  have c4 : ∀ i, i < (YV p g).n → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i hi => by
    rw [YV_n] at hi; omega_using [hi]
  have e3 := scWords p g
  rw [e3] at h4 d0s d1s d2s dsg r3 s3 f3
  refine ⟨⟨h1, by rw [YV_stk]; omega_using [], by rw [YV_n]; omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, sg, ?_, by rw [YV_sc, YV_n]; decide⟩, kp⟩
  · intro i hi hw
    rw [h3]
    rcases c4 i hi with rfl | rfl | rfl | rfl
    · simp [argR, Lay.alen, YV]
    · simp [argR, Lay.alen, YV]
    · simp [argR, Lay.alen, YV]
    · simp [YV, Lay.awr] at hw
  · intro i hi hw
    rw [h4]
    rcases c4 i hi with rfl | rfl | rfl | rfl
    any_goals simp [YV, Lay.awr] at hw
    simp [argR, Lay.alen, YV]
  · rw [h4]; simp [gR, Lay.n, YV]
  · intro i hi j hj hne hw
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> rcases c4 j hj with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | skip
    all_goals simp only [YV_awr0, YV_awr1, YV_awr2, YV_awr3, Bool.or_false, Bool.or_true,
      Bool.false_eq_true] at hw
    all_goals simp only [argR, YV_alen0, YV_alen1, YV_alen2, YV_alen3]
    exacts [d0s, d1s, d2s, d0s.symm, d1s.symm, d2s.symm]
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;>
      simp only [argR, gR, YV_n, YV_alen0, YV_alen1, YV_alen2, YV_alen3]
    · exact d0g.symm
    · exact d1g.symm
    · exact d2g.symm
    · exact dsg.symm
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;>
      simp only [argR, YV_alen0, YV_alen1, YV_alen2, YV_alen3]
    exacts [r0, r1, r2, r3]
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;>
      simp only [argR, YV_stk, YV_alen0, YV_alen1, YV_alen2, YV_alen3]
    exacts [s0, s1, s2, s3]
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> simp only [YV_alen0, YV_alen1, YV_alen2, YV_alen3]
    exacts [f0, f1, f2, f3]

theorem pub_of {p : Params} {g : Nat} {s₀ s₀' : State} (h : (verifyCoreContract p g X86.abi 96).pub s₀ s₀') :
    TPub (YV p g) (lkC p) s₀ s₀' := by
  sig_pub [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
  refine ⟨e₁, fun i hi => ?_, ?_⟩
  · rw [YV_n] at hi
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega_using [hi]
    exacts [e₃, e₄, e₅, e₆]
  · simp only [lkC, lkV, vPk, vMu, vSig, addr0]
    exact Proof.MlDsa.KeyGen.leakBytes_inj e₂

end VG.Proof.MlDsa.X86.Verify
