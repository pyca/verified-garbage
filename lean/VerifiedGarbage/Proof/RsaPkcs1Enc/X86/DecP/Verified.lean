module

public import VerifiedGarbage.Proof.Framework.X86.Inline
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Proof.Rsa.PreKey
public import VerifiedGarbage.Proof.Rsa.X86.PrivP.Verified
public import VerifiedGarbage.Proof.RsaPkcs1Enc.Contract
public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86.DecBody
public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86.DecTaint
public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86.DecVerified
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.PrivCallP
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.Vp
public import VerifiedGarbage.Spec.Rsa.PrivatePrecompute
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Rsa.BytesFrame
import VerifiedGarbage.Proof.Rsa.PrivCheck
import VerifiedGarbage.Proof.Rsa.X86.PrivStackSafety
import VerifiedGarbage.Proof.RsaPkcs1Sig.BytesAt
meta import VerifiedGarbage.Impl.RsaPkcs1Enc.X86.Decrypt
meta import VerifiedGarbage.Proof.Framework.X86.RelCT

/-!
# RSAES-PKCS1-v1_5 decryption on x86, given `pre`: the call and the body

## Code proven on narrower permissions

At every stage of a `VP` (`VP.narrow`); the callee's lemmas are
`PrivCallP.lean`'s.
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.X86

open VG VG.X86

/-! ## Narrowing a `VP` -/

/-- A `VP` proven from the states narrowed to `r` and `w` (each run's, from its entry `σ`) holds
of the states themselves, whose permissions cover those. -/
theorem VP.narrow {F G : State → State → Prop} {c : Prog isa} (h : VP F c G)
    (r w : State → List Region) :
    VP (fun σ s => F (σ.withRegions (r σ) (w σ)) (s.withRegions (r σ) (w σ)) ∧
        Covers (r σ ++ w σ) (s.rd ++ s.wr) ∧ Covers (w σ) s.wr) c
      (fun σ s => G (σ.withRegions (r σ) (w σ)) (s.withRegions (r σ) (w σ))) := by
  have run : ∀ σ s, F (σ.withRegions (r σ) (w σ)) (s.withRegions (r σ) (w σ)) →
      Covers (r σ ++ w σ) (s.rd ++ s.wr) → Covers (w σ) s.wr →
      ∃ t n, Exec isa c (s.withRegions (r σ) (w σ)) t n ∧
        Exec isa c s t (n.withRegions s.rd s.wr) ∧
        G (σ.withRegions (r σ) (w σ)) ((n.withRegions s.rd s.wr).withRegions (r σ) (w σ)) := by
    intro σ s hF hc hw
    obtain ⟨t, n, he, hg⟩ := h.wp _ _ hF
    obtain ⟨he', e⟩ := regionModel.inline (s := s) he hc hw
    refine ⟨t, n, he, he', ?_⟩
    change G _ (State.withRegions (State.withRegions n s.rd s.wr) (r σ) (w σ))
    rw [show State.withRegions (State.withRegions n s.rd s.wr) (r σ) (w σ) = n from e]
    exact hg
  refine ⟨fun σ s ⟨hF, hc, hw⟩ => ?_, ?_⟩
  · obtain ⟨t, n, -, he', hg⟩ := run σ s hF hc hw
    exact ⟨t, _, he', hg⟩
  · intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨σ₁, σ₂, ⟨F₁, c₁, w₁⟩, ⟨F₂, c₂, w₂⟩⟩ e₁ e₂
    obtain ⟨u₁, n₁, en₁, x₁, g₁⟩ := run σ₁ s₁ F₁ c₁ w₁
    obtain ⟨u₂, n₂, en₂, x₂, g₂⟩ := run σ₂ s₂ F₂ c₂ w₂
    obtain ⟨rfl, rfl⟩ := Exec.det e₁ x₁
    obtain ⟨rfl, rfl⟩ := Exec.det e₂ x₂
    exact ⟨(h.ct _ _ _ _ _ _ ⟨_, _, F₁, F₂⟩ en₁ en₂).1, σ₁, σ₂, g₁, g₂⟩

end VG.Proof.RsaPkcs1Sig.X86

/-!
## RSAES-PKCS1-v1_5 decryption on x86, given `pre`: the body

`vg_rsa_pkcs1_decrypt_precomputed_body`'s entry has `vg_rsa_pkcs1_decrypt`'s
buffers, `pre` (read) and two more arguments (`EP.layP`, `SP`). The body
copies the call's twenty-two arguments (`privArgsP_vp`), calls
`vg_rsa_private_checked_precomputed` (`call_vpP`), and from there on is
`vg_rsa_pkcs1_decrypt`'s, proven on the states narrowed to its
permissions (`rest_vp`, `VP.narrow`, `bodyP_vp`).
-/

namespace VG.Proof.RsaPkcs1Enc.X86.Dec

open VG VG.Impl.RsaPkcs1Enc.X86.Decrypt VG.Proof.RsaPkcs1Sig.X86
open VG.X86 hiding frameBytes
open VG.X86.Wp
open VG.Proof.Sha256.X86.Variants (Backend)
open VG.Proof.Rsa.X86.PrivChecked (CrtImpl CrtPImpl privCodeP)

/-- `pre`. -/
abbrev preR (pre : BitVec 32) (L : Nat) : Region := ⟨pre.setWidth 64, L * 8⟩

namespace EP

variable (P : EP) (pre : BitVec 32) (L : Nat)

/-- The arguments of `vg_rsa_pkcs1_decrypt_precomputed_body`, in order. -/
abbrev argvP : List (BitVec 32) :=
  [P.out, BitVec.ofNat 32 P.K, P.ml, P.n, BitVec.ofNat 32 P.K, P.e, BitVec.ofNat 32 P.el, P.d,
    BitVec.ofNat 32 P.dl, P.inp, BitVec.ofNat 32 P.K, P.p, BitVec.ofNat 32 P.pl, P.q, BitVec.ofNat 32 P.ql,
    P.dp, BitVec.ofNat 32 P.pl, P.dq, BitVec.ofNat 32 P.ql, P.qinv, BitVec.ofNat 32 P.pl, P.scr,
    BitVec.ofNat 32 P.sl, pre, BitVec.ofNat 32 L]

abbrev roP : List Region := [P.N, P.E, P.D, P.INP, P.PP, P.QQ, P.DP, P.DQ, P.QI, preR pre L]

abbrev layP : Lay where
  B := P.B
  F := frameBytes
  argv := P.argvP pre L
  ro := P.roP pre L
  rw := P.rw
  C := 3448

/-- The permissions `vg_rsa_pkcs1_decrypt`'s proofs are about. -/
abbrev wrB : List Region := P.lay.FR :: P.lay.SAVE :: (P.rw ++ [P.lay.ARGS])

end EP

/-- A state with `vg_rsa_pkcs1_decrypt`'s permissions. -/
abbrev narrowS (P : EP) (s : State) : State := s.withRegions P.ro P.wrB

variable {P : EP} {pre : BitVec 32} {L : Nat}

/-- The state the body starts from. -/
structure InP (P : EP) (pre : BitVec 32) (L : Nat) (σ : State) : Prop where
  ok : (P.layP pre L).Ok σ
  base : In P (narrowS P σ)
  lenEq : L = Spec.Rsa.privatePrecomputedWords P.K P.pl P.ql
  key : Spec.Rsa.privatePrecompute P.nB (pB P σ) (qB P σ) = some (Spec.Rsa.wordsAt σ.mem (pre.setWidth 64) L)

/-- A state of the body, up to the call. -/
abbrev SP (P : EP) (pre : BitVec 32) (L : Nat) (σ s : State) : Prop := InP P pre L σ ∧ (P.layP pre L).St σ s

/-- The call's arguments. -/
abbrev outvP (P : EP) (pre : BitVec 32) (L : Nat) : List (BitVec 32) :=
  privArgvP P.out P.n P.e P.inp P.p P.q P.dp P.dq P.qinv P.scr pre P.K P.el P.pl P.ql P.sl L

/-- The first `k` of them in the frame. -/
def SlotsP (P : EP) (pre : BitVec 32) (L : Nat) (m : Mem) (k : Nat) : Prop :=
  ∀ i < k, m.readW ((P.layP pre L).fr (4 * i)) 32 = (outvP P pre L).getD i 0

/-- Before the call. -/
def R1P (P : EP) (pre : BitVec 32) (L : Nat) (σ s : State) : Prop := SP P pre L σ s ∧ SlotsP P pre L s.mem 22

/-- After the call. -/
def R2W (P : EP) (pre : BitVec 32) (L : Nat) (σ s : State) : Prop :=
  SP P pre L σ s ∧ Priv P σ s.mem (s.gpr .eax)

/-- A buffer only read misses what the body writes. -/
theorem lay_ro_apart {Ly : Lay} {σ : State} (h : Ly.Ok σ) {R : Region} (hR : R ∈ Ly.ro) :
    ∀ r ∈ Ly.W, R.Disjoint r := by
  intro r hr
  simp only [Lay.W, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | hr | rfl
  · exact ((h.stk R (List.mem_append_left _ hR)).sub_left Lay.FR_stk).symm
  · exact (h.wro r hr R (List.mem_append_left _ hR)).symm
  · exact ((h.stk R (List.mem_append_left _ hR)).sub_left Lay.low_stk).symm

theorem SP.nB {σ s : State} (hs : SP P pre L σ s) : Spec.Rsa.bytesAt s.mem (P.n.setWidth 64) P.K = P.nB :=
  (hs.2.ro (R := P.N) (by simp)).trans hs.1.base.nB

theorem SP.eB {σ s : State} (hs : SP P pre L σ s) : Spec.Rsa.bytesAt s.mem (P.e.setWidth 64) P.el = P.eB :=
  (hs.2.ro (R := P.E) (by simp)).trans hs.1.base.eB

/-! ## The call's arguments -/

theorem copySlotP {σ s : State} {i j : Nat} (h : SP P pre L σ s) (hs : SlotsP P pre L s.mem i) (hi : i < 22)
    (hj : j < 25) (hv : (P.argvP pre L).getD j 0 = (outvP P pre L).getD i 0) {is : List Instr}
    {Q : State → Prop} (kk : ∀ t, SP P pre L σ t → SlotsP P pre L t.mem (i + 1) → WP isa (.block is) t Q) :
    WP isa (.block (copyArg j i ++ is)) s Q := by
  refine h.2.wp_arg (j := j) (by simp only [EP.argvP, List.length_cons, List.length_nil]; omega_using [hj])
    (by decide) fun t1 s1 u1 => ?_
  refine s1.wp_strFr (d := 4 * i) (by show 4 * i + 4 ≤ frameBytes; simp only [frameBytes]; omega_using [hi])
    fun t2 s2 m2 => kk t2 ⟨h.1, s2⟩ ?_
  intro k hk
  rw [m2.mem]
  rcases (by omega_using [hk] : k = i ∨ k < i) with rfl | hki
  · rw [Mem.readW_writeW_self32, u1.gpr, hv]
  · rw [Lay.readW_fr_other _ _ _ (by omega_using [hki]) (by omega_using [hi, hk]) (by omega_using [hi]), u1.mem]
    exact hs k hki

theorem privArgsP_eq : privArgsP = copyArg 0 0 ++ copyArg 4 1 ++ copyArg 3 2 ++ copyArg 4 3 ++ copyArg 5 4 ++ copyArg 6 5 ++ copyArg 9 6 ++ copyArg 4 7 ++ copyArg 11 8 ++ copyArg 12 9 ++ copyArg 13 10 ++ copyArg 14 11 ++ copyArg 15 12 ++ copyArg 16 13 ++ copyArg 17 14 ++ copyArg 18 15 ++ copyArg 19 16 ++ copyArg 20 17 ++ copyArg 21 18 ++ copyArg 22 19 ++ copyArg 23 20 ++ copyArg 24 21 := by decide

theorem privArgsP_wp {σ s : State} (h : SP P pre L σ s) : WP isa (.block privArgsP) s (R1P P pre L σ) := by
  rw [privArgsP_eq]
  simp only [List.append_assoc]
  have h0 := h
  have z0 : SlotsP P pre L s.mem 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)
  refine copySlotP h0 z0 (by decide) (j := 0) (by decide) rfl fun t1 h1 z1 => ?_
  refine copySlotP h1 z1 (by decide) (j := 4) (by decide) rfl fun t2 h2 z2 => ?_
  refine copySlotP h2 z2 (by decide) (j := 3) (by decide) rfl fun t3 h3 z3 => ?_
  refine copySlotP h3 z3 (by decide) (j := 4) (by decide) rfl fun t4 h4 z4 => ?_
  refine copySlotP h4 z4 (by decide) (j := 5) (by decide) rfl fun t5 h5 z5 => ?_
  refine copySlotP h5 z5 (by decide) (j := 6) (by decide) rfl fun t6 h6 z6 => ?_
  refine copySlotP h6 z6 (by decide) (j := 9) (by decide) rfl fun t7 h7 z7 => ?_
  refine copySlotP h7 z7 (by decide) (j := 4) (by decide) rfl fun t8 h8 z8 => ?_
  refine copySlotP h8 z8 (by decide) (j := 11) (by decide) rfl fun t9 h9 z9 => ?_
  refine copySlotP h9 z9 (by decide) (j := 12) (by decide) rfl fun t10 h10 z10 => ?_
  refine copySlotP h10 z10 (by decide) (j := 13) (by decide) rfl fun t11 h11 z11 => ?_
  refine copySlotP h11 z11 (by decide) (j := 14) (by decide) rfl fun t12 h12 z12 => ?_
  refine copySlotP h12 z12 (by decide) (j := 15) (by decide) rfl fun t13 h13 z13 => ?_
  refine copySlotP h13 z13 (by decide) (j := 16) (by decide) rfl fun t14 h14 z14 => ?_
  refine copySlotP h14 z14 (by decide) (j := 17) (by decide) rfl fun t15 h15 z15 => ?_
  refine copySlotP h15 z15 (by decide) (j := 18) (by decide) rfl fun t16 h16 z16 => ?_
  refine copySlotP h16 z16 (by decide) (j := 19) (by decide) rfl fun t17 h17 z17 => ?_
  refine copySlotP h17 z17 (by decide) (j := 20) (by decide) rfl fun t18 h18 z18 => ?_
  refine copySlotP h18 z18 (by decide) (j := 21) (by decide) rfl fun t19 h19 z19 => ?_
  refine copySlotP h19 z19 (by decide) (j := 22) (by decide) rfl fun t20 h20 z20 => ?_
  refine copySlotP h20 z20 (by decide) (j := 23) (by decide) rfl fun t21 h21 z21 => ?_
  refine copySlotP h21 z21 (by decide) (j := 24) (by decide) rfl fun t22 h22 z22 => ?_
  exact WP.block_nil ⟨h22, z22⟩

theorem privArgsP_taint : TaintOk [.esp] (.block privArgsP) := ⟨_, by taint_decide⟩

theorem privArgsP_vp : VP (SP P pre L) (.block privArgsP) (R1P P pre L) :=
  VP.taint [.esp] privArgsP_taint (fun _ _ _ _ h₁ h₂ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    rw [h₁.2.sp, h₂.2.sp]) fun _ _ h => privArgsP_wp h

/-! ## The call -/

theorem InP.fit {σ : State} (h : InP P pre L σ) : P.B.toNat + 224 ≤ 2 ^ 32 := by
  have := h.ok.fit
  simp only [Lay.A, EP.argvP, List.length_cons, List.length_nil, frameBytes] at this
  omega_using [this]

theorem InP.BC {σ : State} (h : InP P pre L σ) : 3448 ≤ P.B.toNat := h.ok.BC

theorem SP.callN {σ s : State} (hs : SP P pre L σ s) :
    Spec.Rsa.bytesAt s.callEntry.mem (P.n.setWidth 64) P.K = P.nB :=
  (hs.2.callEntry_ro (R := P.N) (by show (4 : Nat) ≤ 3448; decide) (by simp)).trans hs.1.base.nB

theorem SP.callWords {σ s : State} (hs : SP P pre L σ s) :
    Spec.Rsa.wordsAt s.callEntry.mem (pre.setWidth 64) L = Spec.Rsa.wordsAt σ.mem (pre.setWidth 64) L := by
  have fit : (pre.setWidth 64).toNat + 8 * L ≤ 2 ^ 32 := by
    have := hs.1.ok.fits (preR pre L) (List.mem_append_left _ (by simp))
    simp only at this; omega_using [this]
  have sep : ∀ r ∈ (P.layP pre L).W, (⟨pre.setWidth 64, 8 * L⟩ : Region).Disjoint r := by
    rw [show 8 * L = L * 8 from Nat.mul_comm _ _]
    exact lay_ro_apart hs.1.ok (R := preR pre L) (by simp)
  rw [Proof.Rsa.wordsAt_frame (hs.2.callEntry_frame (by show (4 : Nat) ≤ 3448; decide)) (by omega_using [fit]) (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact sep _ (by simp [Lay.W])),
    Proof.Rsa.wordsAt_frame hs.2.frame (by omega_using [fit]) sep]

theorem R1P.privArgsP {σ s : State} (h : R1P P pre L σ s) :
    PrivArgsP s P.out P.n P.e P.inp P.p P.q P.dp P.dq P.qinv P.scr pre P.K P.el P.pl P.ql P.sl L := by
  obtain ⟨hs, sl⟩ := h
  have ok := hs.1.ok
  have fit := hs.1.fit
  have bc := hs.1.BC
  have hsp : s.gpr .esp = P.B := hs.2.sp
  have base := hs.1.base
  have argsP : ∀ i < 22, s.mem.readW (addr (s.gpr .esp) (4 * i)) 32 = (outvP P pre L).getD i 0 := by
    intro i hi
    have hd : 4 * i < (P.layP pre L).F + 20 + (P.layP pre L).A := by
      simp only [Lay.A, EP.argvP, List.length_cons, List.length_nil, frameBytes]; omega_using [hi]
    rw [hsp, ok.addrB hd]
    exact sl i hi
  have key : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt σ.mem (P.n.setWidth 64) P.K)
      (Spec.Rsa.bytesAt σ.mem (P.p.setWidth 64) P.pl) (Spec.Rsa.bytesAt σ.mem (P.q.setWidth 64) P.ql) =
      some (Spec.Rsa.wordsAt σ.mem (pre.setWidth 64) L) := by
    have k := hs.1.key
    rw [← base.nB] at k
    exact k
  have c4 : (4 : Nat) ≤ (P.layP pre L).C := by show (4 : Nat) ≤ 3448; decide
  rw [← hs.2.callEntry_ro (R := P.N) c4 (by simp), ← hs.2.callEntry_ro (R := P.PP) c4 (by simp),
    ← hs.2.callEntry_ro (R := P.QQ) c4 (by simp), ← hs.callWords] at key
  refine ⟨⟨fun i hi => ?_, ?_, ?_, base.kv, base.el1, base.elK, base.pl1, base.plK, base.ql1, base.qlK, base.slK,
    base.sl32⟩, argsP, ?_, hs.1.lenEq, key⟩
  · rw [argsP i (by omega_using [hi])]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 by omega_using [hi]) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [hsp]; exact bc
  · rw [hsp]; omega_using [fit]
  · rw [hsp]; omega_using [fit]

/-- `privNameP`: `vg_rsa_private_checked_precomputed` over `c`. -/
def privNameP (c : CrtImpl) : String := "vg_rsa_private_checked_precomputed" ++ c.suffix

theorem call_vpP (c : CrtImpl) (w : CrtPImpl) :
    VP (R1P P pre L) (.call (privNameP c) (privCodeP c w)) (R2W P pre L) := by
  have hv := Proof.Rsa.X86.PrivChecked.code_verifiedP c w
  have hst := Proof.Rsa.X86.PrivChecked.code_stackP c w
  refine VP.call hv.1 hv.2.1 (Proof.Rsa.X86.PrivChecked.privateCodeP_noSp c w)
    (privRdP P.n P.e P.inp P.p P.q P.dp P.dq P.qinv pre P.K P.el P.pl P.ql L)
    (privWrP P.B P.out P.scr P.K P.sl) (fun σ s h => ?_) (fun σ s h => ?_) (fun σ s h => ?_)
    (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by rw [h₁.1.2.sp, h₂.1.2.sp]) (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_)
    (fun σ s s' h rd wr cs fr po => ?_)
  · -- The callee's precondition.
    have hs := h.1
    have ok := hs.1.ok
    have hp := h.privArgsP
    have fit := hs.1.fit
    have args0 : (⟨P.B.setWidth 64, 88⟩ : Region) = ⟨(P.layP pre L).fr 0, 88⟩ := by simp
    have hsp : s.gpr .esp = P.B := hs.2.sp
    rw [← hsp] at args0
    rw [← hsp]
    refine priv_preP hp ?_ ?_ ?_ ?_
    · intro w hw r hr
      have hr' : r ∈ (P.layP pre L).ro := by
        simp only [privRdP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      simp only [privWrP, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ok.rw_ro (w := P.OUT) (by simp) hr'
      · exact ok.rw_ro (w := P.SCR) (by simp) hr'
      · rw [args0]; exact ok.stk_fr (.inl hr') (by simp only [frameBytes]; omega_using [])
    · simp only [privWrP, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      have ww := ok.wrw
      simp only [EP.rw, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at ww
      refine ⟨⟨ww.1.2, ?_⟩, ?_, fun _ h => h.elim⟩
      · rw [args0]; exact (ok.stk_fr (R := P.OUT) (.inr (by simp)) (by simp only [frameBytes]; omega_using [])).symm
      · rw [args0]; exact (ok.stk_fr (R := P.SCR) (.inr (by simp)) (by simp only [frameBytes]; omega_using [])).symm
    · intro r hr
      rw [hsp, ← show (P.layP pre L).B = P.B from rfl, ok.low_eq]
      simp only [privWrP, privRdP, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok.low_buf (R := P.OUT) (.inr (by simp))
      · exact ok.low_buf (R := P.SCR) (.inr (by simp))
      · rw [args0]; exact (Lay.fr_low (by omega_using []) (by show (3448 : Nat) ≤ 2 ^ 32; decide)).symm
      all_goals exact ok.low_buf (.inl (by simp))
    · intro r hr
      simp only [privWrP, privRdP, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok.fits P.OUT (by simp)
      · exact ok.fits P.SCR (by simp)
      · rw [hsp]
        show (P.B.setWidth 64).toNat + 88 ≤ 2 ^ 32
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := P.B.isLt; omega_using [])]
        omega_using [fit]
      all_goals exact ok.fits _ (by simp)
  · -- What the callee is given is ours.
    have hs := h.1
    have hro : ∀ R ∈ (P.layP pre L).ro, Covers [R] (s.rd ++ s.wr) := fun R hR =>
      Covers.of_mem fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hs.2.inRo hR
    have hrw : ∀ R ∈ (P.layP pre L).rw, Covers [R] s.wr := fun R hR =>
      Covers.of_mem fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hs.2.inRw hR
    have hA : Covers [⟨P.B.setWidth 64, 88⟩] s.wr := by
      have := hs.2.inFr (d := 0) (n := 88) (by simp only [frameBytes]; omega_using [])
      simp only [Lay.fr, BitVec.add_zero] at this
      exact Covers.one this
    have wr : Covers (privWrP P.B P.out P.scr P.K P.sl) s.wr :=
      (hrw P.OUT (by simp)).cons ((hrw P.SCR (by simp)).cons (hA.cons Covers.nil))
    refine ⟨Covers.append_left ?_ wr.right, wr⟩
    refine (hro P.N (by simp)).cons ((hro P.E (by simp)).cons ((hro P.INP (by simp)).cons ((hro P.PP (by simp)).cons
      ((hro P.QQ (by simp)).cons ((hro P.DP (by simp)).cons ((hro P.DQ (by simp)).cons
      ((hro P.QI (by simp)).cons ((hro (preR pre L) (by simp)).cons Covers.nil))))))))
  · rw [show s.gpr .esp = P.B from h.1.2.sp]
    have := h.1.1.BC
    simp only [Proof.Rsa.X86.PrivChecked.stackBytes] at hst
    omega_using [hst, this]
  · have k₁ := h₁.privArgsP.key
    have k₂ := h₂.privArgsP.key
    rw [h₁.1.callN] at k₁
    rw [h₂.1.callN] at k₂
    have w₁ := preModulus k₁
    have w₂ := preModulus k₂
    rw [← w₂] at w₁
    have hl : P.nB.length = P.K := by rw [← h₁.1.1.base.nB, Proof.RsaPkcs1Sig.bytesAt_len]
    rw [hl] at w₁
    refine priv_pubP (h₁.privArgsP) (h₂.privArgsP) (by rw [h₁.1.2.sp, h₂.1.2.sp]) ?_ ?_ ?_ ?_
      (Option.some.inj w₁) _ _
    · rw [h₁.1.nB, h₂.1.nB]
    · rw [h₁.1.eB, h₂.1.eB]
    · rw [h₁.1.2.sp, h₁.1.1.ok.low_eq]
      exact h₁.1.1.ok.low_buf (R := P.N) (.inl (by simp))
    · rw [h₁.1.2.sp, h₁.1.1.ok.low_eq]
      exact h₁.1.1.ok.low_buf (R := P.E) (.inl (by simp))
  · -- After the call.
    have hh := h
    obtain ⟨hs, -⟩ := h
    have ok := hs.1.ok
    have hsp : s.gpr .esp = P.B := hs.2.sp
    have low : Region.Sub (below (s.gpr .esp) (stackUse (privCodeP c w) + 4))
        (P.layP pre L).LOW := by
      rw [hsp, ← show (P.layP pre L).B = P.B from rfl, ← ok.low_eq]
      simp only [Proof.Rsa.X86.PrivChecked.stackBytes] at hst
      exact below_sub (by simp only; omega_using [hst]) ok.BC
    have st : (P.layP pre L).St σ s' := hs.2.write fr (fun r hr => by
      simp only [privWrP, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨P.OUT, by simp, fun _ h => h⟩
      · exact ⟨P.SCR, by simp, fun _ h => h⟩
      · refine ⟨(P.layP pre L).FR, by simp, ?_⟩
        have : (⟨P.B.setWidth 64, 88⟩ : Region) = ⟨(P.layP pre L).fr 0, 88⟩ := by simp
        rw [this]; exact Offset.sub_base _ (by simp only [frameBytes]; omega_using [])
      · exact ⟨(P.layP pre L).LOW, by simp, low⟩) rd wr (cs .esp (by simp [calleeSaved]))
    refine ⟨⟨hs.1, st⟩, ?_⟩
    obtain ⟨s₂, m₂, g₂, po⟩ := po
    have := priv_postP hh.privArgsP po
    rw [m₂, g₂ .eax (by decide)] at this
    have ro := fun {R : Region} (hR : R ∈ (P.layP pre L).ro) => hs.2.callEntry_ro (by show 4 ≤ 3448; decide) hR
    rw [ro (R := P.N) (by simp), show Spec.Rsa.bytesAt σ.mem P.N.base P.N.len = P.nB from hs.1.base.nB,
      ro (R := P.E) (by simp), show Spec.Rsa.bytesAt σ.mem P.E.base P.E.len = P.eB from hs.1.base.eB,
      ro (R := P.INP) (by simp),
      ro (R := P.PP) (by simp), ro (R := P.QQ) (by simp), ro (R := P.DP) (by simp), ro (R := P.DQ) (by simp),
      ro (R := P.QI) (by simp)] at this
    exact this

/-! ## The rest, on the narrowed states -/

/-- After the call, `vg_rsa_pkcs1_decrypt`'s state, narrowed. -/
theorem R2W.narrow {σ s : State} (h : R2W P pre L σ s) :
    R2 P (narrowS P σ) (narrowS P s) ∧ Covers (P.ro ++ P.wrB) (s.rd ++ s.wr) ∧ Covers P.wrB s.wr := by
  obtain ⟨⟨hin, st⟩, out⟩ := h
  have ok := hin.ok
  have mW : ∀ r ∈ (P.layP pre L).FR :: (P.layP pre L).SAVE :: (P.layP pre L).rw, r ∈ s.wr := fun r hr => by
    rw [st.wr]; exact ok.wr r hr
  obtain ⟨k, hk, hA⟩ := ok.argsW
  have mA : (⟨(P.layP pre L).fr ((P.layP pre L).F + 20), k⟩ : Region) ∈ s.wr := by rw [st.wr]; exact hA
  have wB : Covers P.wrB s.wr := by
    refine Covers.of_sub fun r hr => ?_
    simp only [EP.wrB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, mW _ List.mem_cons_self, 0, by simp, by simp⟩
    · exact ⟨_, mW _ (List.mem_cons_of_mem _ List.mem_cons_self), 0, by simp, by simp⟩
    · exact ⟨P.OUT, mW _ (by simp), 0, by simp, by simp⟩
    · exact ⟨P.ML, mW _ (by simp), 0, by simp, by simp⟩
    · exact ⟨P.SCR, mW _ (by simp), 0, by simp, by simp⟩
    · exact ⟨_, mA, 0, by simp, Nat.le_trans (by simp [Lay.A, EP.argvP]) hk⟩
  refine ⟨⟨⟨hin.base, ⟨hin.base.ok, st.sp, rfl, rfl, st.frame⟩⟩, out⟩,
    Covers.append_left ?_ wB.right, wB⟩
  exact Covers.left (Covers.of_mem fun r hr => by
    rw [st.rd]
    apply ok.rd
    simp only [EP.ro, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

/-- `vg_rsa_pkcs1_decrypt`'s body after the call. -/
abbrev restCode (v : Backend) : Prog isa :=
  .seq (.block (saveR ++ dZero)) (.seq zeroLoop
    (.seq (.block dCopy) (.seq Impl.Bignum.X86.copyBytes (.seq (hashD v.F) (.seq (kdkMac v.F) (.seq (clLoop v.F)
    (.seq (amLoop v.F) (.seq alPart selPart))))))))

theorem rest_vp (v : Backend) : VP (R2 P) (restCode v) (Fin P) :=
  dZero_vp.seq (zero_vp.seq (dCopy_vp.seq (copy_vp.seq ((hashD_vp v).seq
    ((kdkMac_vp v).seq ((clLoop_vp v).seq ((amLoop_vp v).seq (alPart_vp.seq selPart_vp))))))))

/-- The body: the result, of the states narrowed (`Fin`). -/
theorem bodyP_vp (v : Backend) (c : CrtImpl) (w : CrtPImpl) :
    VP (SP P pre L) (body v.F (privNameP c) (privCodeP c w) privArgsP)
      (fun σ s => Fin P (narrowS P σ) (narrowS P s)) :=
  privArgsP_vp.seq ((call_vpP c w).seq (((rest_vp (P := P) v).narrow (fun _ => P.ro) (fun _ => P.wrB)).mono
    (fun _ _ h => h.narrow) fun _ _ h => h))

theorem bodyP_noSp (v : Backend) (c : CrtImpl) (w : CrtPImpl) :
    NoSp (body v.F (privNameP c) (privCodeP c w) privArgsP) := by
  have h := body_noSp v c
  unfold body at h ⊢
  exact noSp_seq (.of_all (by decide +kernel))
    (noSp_seq (noSp_call (Proof.Rsa.X86.PrivChecked.privateCodeP_noSp c w)) (fun i hi => h i (by
      simp only [instrs, List.mem_append] at hi ⊢; exact .inr (.inr hi))))

theorem bodyP_fp (v : Backend) (c : CrtImpl) (w : CrtPImpl) :
    noFp (body v.F (privNameP c) (privCodeP c w) privArgsP) = true := by
  have h := noFp_instrs (body_fp v c)
  unfold body at h ⊢
  exact noFp_seq (by decide +kernel) (noFp_seq (noFp_call (Proof.Rsa.X86.PrivChecked.privateCodeP_fp c w))
    (noFp_of_instrs fun i hi => h i (by simp only [instrs, List.mem_append] at hi ⊢; exact .inr (.inr hi))))

end VG.Proof.RsaPkcs1Enc.X86.Dec

end

/-!
# RSAES-PKCS1-v1_5 decryption on x86, given `pre`: verified

`vg_rsa_pkcs1_decrypt_precomputed_body`, calling `vg_rsa_private_checked_precomputed`:
its entry (`in_of_preP`), the frames around the body (`wrap_ok`, `wrap_ct`),
and a state that meets its contract, with a real key (`satisfiablePre`):
verified (`decryptPrecomputed_verified`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.X86.Dec

open VG VG.Impl.RsaPkcs1Enc.X86.Decrypt VG.Proof.RsaPkcs1Sig.X86
open VG.X86 hiding frameBytes
open VG.Proof.Sha256.X86.Variants (Backend)
open VG.Proof.Rsa.X86.PrivChecked (CrtImpl CrtPImpl privCodeP crtPBaseline)
open VG.Proof.Rsa.PreKey (keyIn keyMem key_pre_of)

/-- The contract, with the stack of `vg_rsa_pkcs1_decrypt`. -/
abbrev specP : Contract isa := Proof.RsaPkcs1Enc.decryptPrecomputedBodyContract abi stackBytes

/-- `vg_rsa_pkcs1_decrypt`'s layout, of the state narrowed to its permissions. -/
theorem ok_narrow {P : EP} {pre : BitVec 32} {L : Nat} {σ : State} (h : (P.layP pre L).Ok σ) :
    P.lay.Ok (narrowS P σ) := by
  have fit := h.fit
  simp only [Lay.A, EP.argvP, List.length_cons, List.length_nil] at fit
  have args100 : Region.Sub P.lay.ARGS (P.layP pre L).ARGS := by
    simp only [Lay.ARGS, Lay.A, EP.argv, EP.argvP, List.length_cons, List.length_nil]
    exact Region.sub_prefix (by omega_using [])
  have subro : ∀ r ∈ P.ro, r ∈ (P.layP pre L).ro := by
    intro r hr
    simp only [EP.ro, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have sub : ∀ r ∈ P.ro ++ P.rw, r ∈ (P.layP pre L).ro ++ (P.layP pre L).rw := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (subro r hr)
    · exact List.mem_append_right _ hr
  refine ⟨h.sp, fun _ hr => hr,
    fun _ hr => (List.cons_subset_cons _ (List.cons_subset_cons _ (List.subset_append_left _ _))) hr,
    ⟨_, Nat.le_refl _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_singleton_self _)))⟩, h.BC, ?_, fun r hr => h.stk r (sub r hr), h.ret, ?_, h.wrw,
    fun r hr => h.fits r (sub r hr), ?_⟩
  · simp only [Lay.A, EP.argv, List.length_cons, List.length_nil]; omega_using [fit]
  · intro w hw r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.wro w hw r (List.mem_append_left _ (subro r hr))
    · obtain rfl := List.mem_singleton.mp hr
      exact (h.wro w hw _ (List.mem_append_right _ (List.mem_singleton_self _))).sub_right args100
  · intro j hj
    have hj' : j < 23 := by simpa only [EP.argv, List.length_cons, List.length_nil] using hj
    rw [show P.lay.argv.getD j 0 = (P.layP pre L).argv.getD j 0 by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 by omega_using [hj']) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl]
    exact h.args j (by simp only [EP.argvP, List.length_cons, List.length_nil]; omega_using [hj'])

theorem ep_layP (s : State) (pre : BitVec 32) (L : Nat) :
    (ep s).layP pre L = layOf frameBytes ((ep s).argvP pre L) ((ep s).roP pre L) (ep s).rw s 3448 := rfl

theorem in_of_preP {s : State} (h : specP.pre s) :
    InP (ep s) (arg s 23) (arg s 24).toNat (entered frameBytes s) := by
  sig_pre [Proof.RsaPkcs1Enc.decryptPrecomputedBodyContract, Proof.RsaPkcs1Enc.decryptPrecomputedBodySig,
    Proof.RsaPkcs1Enc.decryptSig, abi, argSlots, argVal, argBytes, stackBelow] at h
  -- The lengths the contract states equal, rewritten in the precondition before it is split: a rewrite
  -- of a fact among the hundred it splits into replaces the fact in a context of that size.
  obtain ⟨olk, ilk, dpl, qil, dql⟩ : (arg s 1).toNat = (arg s 4).toNat ∧ (arg s 10).toNat = (arg s 4).toNat ∧
      (arg s 16).toNat = (arg s 12).toNat ∧ (arg s 20).toNat = (arg s 12).toNat ∧
      (arg s 18).toNat = (arg s 14).toNat := by
    sig_split h
    rename_i hsp hsa hrd hwr oM oN oE oD oI oP oQ oDP oDQ oQI oS oPre oA mN mE mD mI mP mQ mDP mDQ mQI mS mPre mA
      nS nA eS eA dS dA iS iA pS pA qS qA dpS dpA dqS dqA qiS qiA sPre sA preA
      rO rM rN rE rD rI rP rQ rDP rDQ rQI rS rPre rA kO kM kN kE kD kI kP kQ kDP kDQ kQI kS kPre kA
      fO fM fN fE fD fI fP fQ fDP fDQ fQI fS fPre kv olk ilk el1 elK dl1 dlK
      pl1 plK ql1 qlK dpl qil dql slK plen
    exact ⟨olk, ilk, dpl, qil, dql⟩
  have a1 : arg s 1 = arg s 4 := BitVec.eq_of_toNat_eq olk
  have a10 : arg s 10 = arg s 4 := BitVec.eq_of_toNat_eq ilk
  have a16 : arg s 16 = arg s 12 := BitVec.eq_of_toNat_eq dpl
  have a20 : arg s 20 = arg s 12 := BitVec.eq_of_toNat_eq qil
  have a18 : arg s 18 = arg s 14 := BitVec.eq_of_toNat_eq dql
  rw [olk, ilk, dpl, qil, dql] at h
  simp only [stackBytes, frameBytes, Nat.reduceAdd] at h
  sig_split h
  rename_i hsp hsa hrd hwr oM oN oE oD oI oP oQ oDP oDQ oQI oS oPre oA mN mE mD mI mP mQ mDP mDQ mQI mS mPre mA
    nS nA eS eA dS dA iS iA pS pA qS qA dpS dpA dqS dqA qiS qiA sPre sA preA
    rO rM rN rE rD rI rP rQ rDP rDQ rQI rS rPre rA kO kM kN kE kD kI kP kQ kDP kDQ kQI kS kPre kA
    fO fM fN fE fD fI fP fQ fDP fDQ fQI fS fPre kv _ _ el1 elK dl1 dlK
    pl1 plK ql1 qlK _ _ _ slK plen
  have h16 : 4 * Impl.RsaPkcs1Sig.X86.savedRegs.length ≤ (s.gpr .esp).toNat := by
    simp only [Impl.RsaPkcs1Sig.X86.savedRegs, List.length_cons, List.length_nil]; omega_arith
  have hpush : Frame [below (s.gpr .esp) (4 * Impl.RsaPkcs1Sig.X86.savedRegs.length)] s.mem
      (entered frameBytes s).mem :=
    pushed_frame (by decide) h16
  have below16 : Region.Sub (below (s.gpr .esp) (4 * Impl.RsaPkcs1Sig.X86.savedRegs.length))
      ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 3568, 3568⟩ := by
    simp only [below, Impl.RsaPkcs1Sig.X86.savedRegs, List.length_cons, List.length_nil]
    rw [Taint.sub_setWidth (by omega_arith)]
    exact Offset.sub_below _ (by omega_arith) (by omega_arith)
  have sl32 : (arg s 22).toNat < 2 ^ 32 := (arg s 22).isLt
  have bytesE := fun {x : BitVec 32} {k : Nat}
      (hk : (⟨(s.gpr .esp).setWidth 64 - 3568#64, 3568⟩ : Region).Disjoint ⟨x.setWidth 64, k⟩) (hl : k ≤ 2 ^ 64) =>
    Proof.RsaPkcs1Sig.bytesAt_frame hpush (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (hk.sub_left below16).symm) hl
  have ok : ((ep s).layP (arg s 23) (arg s 24).toNat).Ok (entered frameBytes s) := by
    rw [ep_layP]
    refine ok_entered (S := 3568) rfl (by decide) hsp (by simp) (by simp; omega_arith) hrd
      (by rw [hwr]; rfl) ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [EP.roP, EP.rw, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [kN, kE, kD, kI, kP, kQ, kDP, kDQ, kQI, kPre, kO, kM, kS]
    · intro r hr
      simp only [EP.rw, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [rO, rM, rS]
    · intro w hw r hr
      simp only [EP.rw, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [EP.roP, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hw with rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [oN, oE, oD, oI, oP, oQ, oDP, oDQ, oQI, oPre, oA, mN, mE, mD, mI, mP, mQ, mDP, mDQ, mQI, mPre, mA,
        nS.symm, eS.symm, dS.symm, iS.symm, pS.symm, qS.symm, dpS.symm, dqS.symm, qiS.symm, sPre, sA]
    · refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr mS)
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [oM, oS]
    · intro r hr
      simp only [EP.roP, EP.rw, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [ep, BitVec.toNat_setWidth]
      all_goals first
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 3).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 5).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 7).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 9).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 11).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 13).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 15).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 17).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 19).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 23).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 0).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 2).isLt; omega_arith)]; omega_arith)
        | (rw [Nat.mod_eq_of_lt (by have := (arg s 21).isLt; omega_arith)]; omega_arith)
    · simp only [ep, EP.argvP, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.reduceAdd, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
        List.getD_cons_zero, List.getD_cons_succ, BitVec.ofNat_toNat, BitVec.setWidth_eq, a1, a10, a16, a18, a20,
        and_self]
  have hn := bytesE kN (by have := (arg s 4).isLt; omega_using [])
  have hp := bytesE kP (by have := (arg s 12).isLt; omega_using [])
  have hq := bytesE kQ (by have := (arg s 14).isLt; omega_using [])
  have he := bytesE kE (by have := (arg s 6).isLt; omega_using [])
  refine ⟨ok, ⟨ok_narrow ok, kv, el1, elK, dl1, dlK, pl1, plK, ql1, qlK, slK, sl32, hn, he⟩,
    plen, ?_⟩
  have hw : Spec.Rsa.wordsAt (entered frameBytes s).mem ((arg s 23).setWidth 64) (arg s 24).toNat =
      Spec.Rsa.wordsAt s.mem ((arg s 23).setWidth 64) (arg s 24).toNat :=
    Proof.Rsa.wordsAt_frame hpush (by omega_arith) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [show 8 * (arg s 24).toNat = (arg s 24).toNat * 8 from Nat.mul_comm _ _]
      exact (kPre.sub_left below16).symm)
  change Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt s.mem ((arg s 3).setWidth 64) (arg s 4).toNat)
    (Spec.Rsa.bytesAt (entered frameBytes s).mem ((arg s 11).setWidth 64) (arg s 12).toNat)
    (Spec.Rsa.bytesAt (entered frameBytes s).mem ((arg s 13).setWidth 64) (arg s 14).toNat) =
    some (Spec.Rsa.wordsAt (entered frameBytes s).mem ((arg s 23).setWidth 64) (arg s 24).toNat)
  rw [hp, hq, hw]
  exact h

theorem entered_stateP {s : State} (h : specP.pre s) :
    SP (ep s) (arg s 23) (arg s 24).toNat (entered frameBytes s) (entered frameBytes s) :=
  ⟨in_of_preP h, ⟨(in_of_preP h).ok, (in_of_preP h).ok.sp, rfl, rfl, Frame.refl _ _⟩⟩

/-- The code, with the backend `v` and calling `vg_rsa_private_checked_precomputed` over `c` and `w`. -/
abbrev decryptCodeP (v : Backend) (c : CrtImpl) (w : CrtPImpl) : Prog isa :=
  code v.F (privNameP c) (privCodeP c w) privArgsP

theorem specP_sp {s : State} (h : specP.pre s) :
    stackBytes ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 4 ≤ 2 ^ 32 := by
  sig_pre [Proof.RsaPkcs1Enc.decryptPrecomputedBodyContract, Proof.RsaPkcs1Enc.decryptPrecomputedBodySig,
    Proof.RsaPkcs1Enc.decryptSig, abi, argSlots, argVal, argBytes, stackBelow] at h
  obtain ⟨hsp, hsa, -⟩ := h
  exact ⟨hsp, by omega_using [hsa]⟩

theorem code_okP (v : Backend) (c : CrtImpl) (w : CrtPImpl) {s : State} (h : specP.pre s) :
    WP isa (decryptCodeP v c w) s fun t => abiPreserved s t ∧ specP.post s t := by
  have hin := in_of_preP h
  obtain ⟨hs, hfit⟩ := specP_sp h
  have hsp : 16 + frameBytes ≤ (s.gpr .esp).toNat := by simp only [stackBytes, frameBytes] at hs ⊢; omega_using [hs]
  have hb := (bodyP_vp (P := ep s) (pre := arg s 23) (L := (arg s 24).toNat) v c w).wp _ _ (entered_stateP h)
  refine WP.mono (wrap_ok (F := frameBytes) (by decide) (bodyP_noSp v c w) (bodyP_fp v c w) hsp hfit (W := (ep s).lay.W)
    (Q := fun r m => Res (ep s) (entered frameBytes s) m r) (fun r hr => ?_)
    (WP.mono hb fun u hu => ⟨hu.1.2.frame, hu.2⟩) (fun r m m' fl hres => ?_)) fun t ⟨abi, res⟩ => ⟨abi, ?_⟩
  · have ok := hin.ok
    rw [ep_layP] at ok
    rw [save_eq (argv := (ep s).argvP (arg s 23) (arg s 24).toNat) (ro := (ep s).roP (arg s 23) (arg s 24).toNat)
      (rw := (ep s).rw) (C := 3448) hsp,
      ret_eq (argv := (ep s).argvP (arg s 23) (arg s 24).toNat) (ro := (ep s).roP (arg s 23) (arg s 24).toNat)
      (rw := (ep s).rw) (C := 3448) hsp]
    exact ⟨ok.save_apart r hr, ok.ret_apart r hr⟩
  · have ok := hin.ok
    rw [ep_layP] at ok
    obtain F' := release_frame (argv := (ep s).argvP (arg s 23) (arg s 24).toNat) (ro := (ep s).roP (arg s 23) (arg s 24).toNat) (rw := (ep s).rw) (C := 3448) fl
    obtain hO := VG.Proof.Rsa.rsa_bytes_frame F' (src := ((ep s).out.setWidth 64)) (k := (ep s).K)
      (by show (arg s 4).toNat < 2 ^ 64; have := (arg s 4).isLt; omega_using [this])
      (fun q hq => by rw [List.mem_singleton.mp hq]; exact (ok.stk (ep s).OUT (by simp [layOf])).symm)
    obtain hM := VG.Proof.Rsa.wordsAt_frame F' (p := ((ep s).ml.setWidth 64)) (n := 1) (by decide)
      (fun q hq => by rw [List.mem_singleton.mp hq]; exact (ok.stk (ep s).ML (by simp [layOf])).symm)
    have key : ∀ o, Proof.RsaPkcs1Enc.writtenMsgEnd m ((ep s).out.setWidth 64) ((ep s).ml.setWidth 64) (ep s).K r o →
        Proof.RsaPkcs1Enc.writtenMsgEnd m' ((ep s).out.setWidth 64) ((ep s).ml.setWidth 64) (ep s).K r o := fun o => by
      cases o <;> simp only [Proof.RsaPkcs1Enc.writtenMsgEnd] <;> rw [hO, hM] <;> exact id
    unfold Res at hres ⊢
    exact key _ hres
  · have ok := hin.ok
    rw [ep_layP] at ok
    have ro := fun {R : Region} (hR : R ∈ (ep s).roP (arg s 23) (arg s 24).toNat) => entered_ro hsp ok hR
    sig_post [Proof.RsaPkcs1Enc.decryptPrecomputedBodyContract, Proof.RsaPkcs1Enc.decryptPrecomputedBodySig,
      Proof.RsaPkcs1Enc.decryptSig, abi, argSlots, argVal, argBytes]
    unfold Res at res
    rw [show dB (ep s) (entered frameBytes s) = _ from ro (R := (ep s).D) (by simp),
      show cB (ep s) (entered frameBytes s) = _ from ro (R := (ep s).INP) (by simp),
      show pB (ep s) (entered frameBytes s) = _ from ro (R := (ep s).PP) (by simp),
      show qB (ep s) (entered frameBytes s) = _ from ro (R := (ep s).QQ) (by simp),
      show dpB (ep s) (entered frameBytes s) = _ from ro (R := (ep s).DP) (by simp),
      show dqB (ep s) (entered frameBytes s) = _ from ro (R := (ep s).DQ) (by simp),
      show qiB (ep s) (entered frameBytes s) = _ from ro (R := (ep s).QI) (by simp)] at res
    rw [BitVec.setWidth_append_eq_right]
    exact res

/-- Two entry states with the same public data have the same public parameters, and the same `pre`. -/
theorem ep_eqP {s₁ s₂ : State} (hp : specP.pub s₁ s₂) :
    ep s₁ = ep s₂ ∧ arg s₁ 23 = arg s₂ 23 ∧ arg s₁ 24 = arg s₂ 24 := by
  sig_pub [Proof.RsaPkcs1Enc.decryptPrecomputedBodyContract, Proof.RsaPkcs1Enc.decryptPrecomputedBodySig,
    Proof.RsaPkcs1Enc.decryptSig, abi, argSlots, argVal, argBytes] at hp
  obtain ⟨hsp, hl, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24⟩ := hp
  obtain ⟨hne, -⟩ := List.append_inj hl (by simp [Proof.RsaPkcs1Sig.bytesAt_len, a4, a6])
  obtain ⟨hn, he⟩ := List.append_inj (map_toNat_inj hne) (by simp [Proof.RsaPkcs1Sig.bytesAt_len, a4])
  refine ⟨?_, a23, a24⟩
  simp only [ep]
  rw [hsp, a0, a2, a3, a4, a5, a6, a7, a8, a9, a11, a12, a13, a14, a15, a17, a19, a21, a22]
  rw [a3, a4] at hn
  rw [a5, a6] at he
  rw [hn, he]

theorem code_ctP (v : Backend) (c : CrtImpl) (w : CrtPImpl) :
    ConstantTime isa specP.pre specP.pub (decryptCodeP v c w) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨hep, h23, h24⟩ := ep_eqP hp
  have hsp : s₁.gpr .esp = s₂.gpr .esp := by
    sig_pub [Proof.RsaPkcs1Enc.decryptPrecomputedBodyContract, Proof.RsaPkcs1Enc.decryptPrecomputedBodySig,
      Proof.RsaPkcs1Enc.decryptSig, abi, argSlots, argVal, argBytes] at hp
    exact hp.1
  refine (wrap_ct (F := frameBytes) (bodyP_noSp v c w) (P := fun a b => a = s₁ ∧ b = s₂)
    (fun a b h => by rw [h.1, h.2]; exact hsp) ?_ s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1
  refine (bodyP_vp (P := ep s₁) (pre := arg s₁ 23) (L := (arg s₁ 24).toNat) v c w).ct.mono ?_
    fun _ _ _ => trivial
  rintro a b ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  exact ⟨_, _, entered_stateP h₁, by rw [hep, h23, h24]; exact entered_stateP h₂⟩

/-! ## A state that meets the contract -/

/-- The arguments of `preState`; the key (`keyMem`) has `n` at `0x2000`,
`p` at `0x4200`, `q` at `0x4300` and `pre` at `0x4800`. -/
def preArgs : List Nat := [0x1000, 64, 0x6800, 0x2000, 64, 0x2100, 1, 0x2200, 1, 0x3000, 64, 0x4200, 32, 0x4300, 32, 0x4400, 32, 0x4500, 32, 0x4600, 32, 0xa000, 0x420, 0x4800, 24]

/-- The memory of `preState`: the arguments on the stack from `0x20004`,
and the key. -/
def preMem (a : Addr) : Byte :=
  let i := a.toNat
  bif Nat.ble 0x20004 i && Nat.blt i 0x20068 then
    BitVec.ofNat 8 (preArgs.getD ((i - 0x20004) / 4) 0 / 256 ^ ((i - 0x20004) % 4))
  else bif keyIn i then keyMem a else 0

def preState : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := preMem
  rd := [⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x2200, 1⟩, ⟨0x3000, 64⟩, ⟨0x4200, 32⟩, ⟨0x4300, 32⟩,
    ⟨0x4400, 32⟩, ⟨0x4500, 32⟩, ⟨0x4600, 32⟩, ⟨0x4800, 192⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x6800, 8⟩, ⟨0xA000, 8448⟩, ⟨0x20004, 100⟩]

theorem preState_key : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt preState.mem 0x2000 64)
    (Spec.Rsa.bytesAt preState.mem 0x4200 32) (Spec.Rsa.bytesAt preState.mem 0x4300 32) =
      some (Spec.Rsa.wordsAt preState.mem 0x4800 24) :=
  key_pre_of fun a ha => by
    have hs : (Nat.ble 0x20004 a.toNat && Nat.blt a.toNat 0x20068) = false := by
      simp only [keyIn, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ha
      refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      omega
    show (bif _ then _ else _) = _
    rw [hs, Bool.cond_false, ha, Bool.cond_true]

theorem satisfiablePre : ∃ s, (Proof.RsaPkcs1Enc.decryptPrecomputedBodyContract abi stackBytes).pre s := by
  have a3 : arg preState 3 = 0x2000 := by decide
  have p3 : BitVec.setWidth 64 (arg preState 3) = 0x2000 := by rw [a3]; decide
  have a11 : arg preState 11 = 0x4200 := by decide
  have p11 : BitVec.setWidth 64 (arg preState 11) = 0x4200 := by rw [a11]; decide
  have a13 : arg preState 13 = 0x4300 := by decide
  have p13 : BitVec.setWidth 64 (arg preState 13) = 0x4300 := by rw [a13]; decide
  have a23 : arg preState 23 = 0x4800 := by decide
  have p23 : BitVec.setWidth 64 (arg preState 23) = 0x4800 := by rw [a23]; decide
  have a4 : arg preState 4 = 64 := by decide
  have l4 : (arg preState 4).toNat = 64 := by rw [a4]; decide
  have a12 : arg preState 12 = 32 := by decide
  have l12 : (arg preState 12).toNat = 32 := by rw [a12]; decide
  have a14 : arg preState 14 = 32 := by decide
  have l14 : (arg preState 14).toNat = 32 := by rw [a14]; decide
  have a24 : arg preState 24 = 24 := by decide
  have l24 : (arg preState 24).toNat = 24 := by rw [a24]; decide
  have e : argAddr preState 0 = 0x20004 := by decide
  have esp : preState.gpr .esp = 0x20000 := rfl
  refine ⟨preState, ?_⟩
  sig_pre [Proof.RsaPkcs1Enc.decryptPrecomputedBodyContract, Proof.RsaPkcs1Enc.decryptPrecomputedBodySig,
    Proof.RsaPkcs1Enc.decryptSig, abi, argSlots, argVal, argBytes, stackBelow, e, esp,
    stackBytes, frameBytes, Spec.Rsa.lenValid, Spec.Rsa.scratchWords, Spec.Rsa.privatePrecomputedWords]
  sig_and_intros
  rotate_right
  · rw [p3, p11, p13, p23, l4, l12, l14, l24]; exact preState_key
  all_goals first
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro a h₁ h₂
       sig_simp_only [Region.Contains, preState] at h₁ h₂
       bv_omega)
theorem codeP_noSp (v : Backend) (c : CrtImpl) (w : CrtPImpl) : NoSp (decryptCodeP v c w) :=
  noSp_frame rfl rfl (noSp_seq (noSp_frame rfl rfl (bodyP_noSp v c w)) restore_noSp)

theorem codeP_fp (v : Backend) (c : CrtImpl) (w : CrtPImpl) : noFp (decryptCodeP v c w) = true :=
  wrap_fp (bodyP_fp v c w)

/-- `vg_rsa_pkcs1_decrypt_precomputed_body` with the backend `v`, calling
`vg_rsa_private_checked_precomputed` over `c` and `vg_rsa_private_crt_precomputed`. -/
theorem decryptPrecomputed_verified (v : Backend) (c : CrtImpl) :
    Verified target (decryptCodeP v c crtPBaseline) specP :=
  ⟨fun _ h => let ⟨t, s', he, hq⟩ := code_okP v c crtPBaseline h; ⟨t, s', he, hq.1, hq.2⟩,
    code_ctP v c crtPBaseline, satisfiablePre⟩

end VG.Proof.RsaPkcs1Enc.X86.Dec
