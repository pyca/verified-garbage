module

-- separate module: the entry points of SHAKE and SHA2 share their tree code across CPU variants

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.AArch64.SignDet
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubVerify
public import VerifiedGarbage.Proof.Sha3.AArch64.EntryS
public import VerifiedGarbage.Proof.Framework.AArch64.RecordedFill
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubCalled
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.SigEval

/-! # Sharing SLH-DSA's tree code between the SHAKE variants -/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Shared

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Sha3.AArch64 VG.Proof.Sha3.AArch64
open VG.Impl.SlhDsa.AArch64.Fn
open VG.Spec.SlhDsa
open VG.Proof.SlhDsa.AArch64.KeyGen (Shake6 fnsOf)

def extra : Option String → Nat
  | none => 0
  | some _ => 16

/-- Code verified with some stack is verified with more. -/
theorem moreStack {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {c : Prog isa} {n N : Nat} (hk : (sig.words abi.ptrBits).length ≤ 8) (hn : n ≤ N)
    (hv : Verified target c (sig.contract abi pre post wa n leak))
    (hsat : ∃ s, (sig.contract abi pre post wa N leak).pre s) :
    Verified target c (sig.contract abi pre post wa N leak) :=
  ⟨fun s hs => hv.1 s (FrameAbi.abi.preMono hk hn hs), fun _ _ _ _ _ _ h₁ h₂ hp e₁ e₂ =>
    hv.2.1 _ _ _ _ _ _ (FrameAbi.abi.preMono hk hn h₁) (FrameAbi.abi.preMono hk hn h₂) hp e₁ e₂, hsat⟩

theorem shared_ok {inner : Option String} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {f : String} {fs : List String}
    {name : String} {c : Prog isa} {stack₀ F rb : Nat}
    (hF : frameDS (f :: fs).length 0 = F) (hF' : F < 4096) (hSW : stack₀ + extra inner + F ≤ wiped)
    (hv : Verified target c (sig.contract abi pre post wa stack₀ leak))
    (hs : sideAll (fun i => !i.writesDit) c = true) (hd : 16 * c.aarch64Depth ≤ stack₀)
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x → Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x → Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak)
    (hsat : ∃ s, (sig.contract abi pre post wa (wiped + 16) leak).pre s)
    (hr : sig.retBits abi.ptrBits = rb)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    VerifiedScrubbed target
      (shared rb (f :: fs) name (atDepth inner c))
      (sig.contract (abi.withFns (f :: fs)) pre post wa (wiped + 16) leak) rb := by
  obtain ⟨stack, hle, hSW⟩ : ∃ n, stack₀ ≤ n ∧ n + extra inner + F = wiped :=
    ⟨wiped - extra inner - F, by omega, by omega⟩
  replace hv := moreStack hk hle hv (FrameAbi.abi.stackMono hk (by omega_using [hSW]) hsat)
  replace hd := Nat.le_trans hd hle
  have hW : 64 ≤ wiped ∧ wiped < 4096 ∧ wiped % 16 = 0 := by decide
  generalize hWe : wiped = W at *
  have hok : ScrubAllOk (sig.contract abi pre post wa W leak) W rb := by
    rw [← hr]
    exact scrubAllOk_regs hk (by omega_using [hW]) (Nat.le_refl _) hpostR
  have hvia := via_viaSAt (f := fun _ m => m) (f :: fs) (atDepth inner c) 0
  obtain ⟨s, hs'⟩ := FrameAbi.abi.stackMono hk (Nat.le_add_right _ _) hsat
  have hl8 : 8 * (f :: fs).length ≤ F := by
    have := frameDS_ge (f :: fs).length 0
    rw [hF] at this
    omega_using [this]
  have hFl : frameDS (f :: fs).length 0 < 4096 := by rw [hF]; exact hF'
  have hsat' : (sig.contract abi pre post wa
      (stack + extra inner + frameDS (f :: fs).length 0) leak).pre s := by rw [hF, hSW]; exact hs'
  have hp := f_bodyPre0 (S := f :: fs) (R := []) (stack := stack + extra inner)
    (by simp) hk hl hFl (s := s) hpre hsat'
  have hv' : Verified target (atDepth inner c) (sig.contract abi pre post wa (stack + extra inner) leak) := by
    cases inner with
    | none => exact hv
    | some n => exact hv.framedCall hk hl hd hpostR ⟨_, hp.2.1.1⟩
  have hs' : sideAll (fun i => !i.writesDit) (atDepth inner c) = true := by
    cases inner with
    | none => exact hs
    | some n => exact (sideAll_framed _).trans hs
  have hd' : 16 * (atDepth inner c).aarch64Depth ≤ stack + extra inner := by
    cases inner with
    | none => exact hd
    | some n =>
      rw [atDepth, depth_framed]
      change 16 * (c.aarch64Depth + 1) ≤ stack + 16
      omega
  have hr := VG.Proof.Sha3.AArch64.Verified.via (L := f :: fs) (VG.Proof.Sha3.AArch64.Verified.dL_nil hv')
    hvia (okI_of_sideAll hs') (by omega_using [hd', hl8, hW, hF', hSW]) ⟨_, hp⟩
  have he := VG.Proof.Sha3.AArch64.Verified.entry0 (name := name) (R := []) (stack := stack + extra inner)
    (S := f :: fs) rfl (by simp) hr hk hl hFl (by rw [hvia.depth]; exact hd') hpre hpost
    (fun vs m m₁ m₂ x h _ => hpostR vs m m₁ m₂ x h) (sat_fnsA ⟨_, hsat'⟩) hleak
  simp only [List.length_nil, hF] at he
  have hdc : 16 * (entryS (f :: fs) [] name (viaSAt (f :: fs) 0 (atDepth inner c))).aarch64Depth ≤ W := by
    have hm := frameDS_mod16 (f :: fs).length 0
    show 16 * (max 0 (max (viaSAt (f :: fs) 0 (atDepth inner c)).aarch64Depth 0) + frameDS (f :: fs).length 0 / 16) ≤ W
    rw [hvia.depth, Nat.zero_max, Nat.max_zero]
    omega_using [hm, hd', hF, hSW]
  have hin : ∀ m ∈ inames (entryS (f :: fs) [] name (viaSAt (f :: fs) 0 (atDepth inner c))), m ∈ f :: fs := fun m hm =>
    hvia.inames (inames_of_noIcall (noIcall_of_sideAll hs')) m
      (by simpa only [entryS, inames, List.nil_append, List.append_nil] using hm)
  have hA : FrameAbi (abi.withFns (f :: fs)) := .withFns .abi _
  have hok' : ScrubAllOk (sig.contract (abi.withFns (f :: fs)) pre post wa W leak) W rb :=
    ⟨hok.room, hok.post, fun _ _ hp => hok.pub _ _ (pub_fnsA hp).1⟩
  rw [shared, hWe]
  exact framed_keptS hA (verifiedScrubbedS clearAll_wf (clearAll_keeps _) (by rw [← hSW]; exact he) hok' hW hdc
      (noDit_entryS hvia hs') (fun s₁ s₂ hp m hm => (contract_pub hp).2 m (hin m hm)) hrb)
    (fun s₁ s₂ hp m hm => hp.2 m (hin m (by rwa [inames_scrubAllS] at hm))) hk
    (hA.kept_of_scrub hk (by omega_using [hW]) hok'.scrubOk) (sat_fnsA hsat)

/-- Code with its frame record and those of the functions it calls, and `shared_ok` of it. -/
theorem recorded_ok {inner : Option String} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {f : String} {fs : List String}
    {name : String} {c : Prog isa} {stack F rb : Nat}
    (hF : frameDS (f :: fs).length 0 = F) (hF' : F < 4096) (hSW : stack + 64 + extra inner + F ≤ wiped)
    (hv : Verified target c (sig.contract abi pre post wa stack leak))
    (hs : sideAll (fun i => !i.writesDit) c = true) (hd : 16 * c.aarch64Depth ≤ stack)
    (hp : Impl.Frame.AArch64.plain c .rust true = true)
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x → Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x → Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak)
    (hsat : ∃ s, (sig.contract abi pre post wa (wiped + 16) leak).pre s)
    (hr : sig.retBits abi.ptrBits = rb)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    Verified target (recorded c) (sig.contract abi pre post wa (stack + 64) leak) ∧
      VerifiedScrubbed target
        (shared rb (f :: fs) name (atDepth inner (recorded c)))
        (sig.contract (abi.withFns (f :: fs)) pre post wa (wiped + 16) leak) rb := by
  have hsat' : ∃ s, (sig.contract abi pre post wa (stack + 64) leak).pre s :=
    FrameAbi.abi.stackMono hk (by omega_using [hSW]) hsat
  have hlc : LocalContract abi sig fun n => sig.contract abi pre post wa n leak :=
    .of_bufs hpre hpost (fun vs m m₁ m₂ x hlen _ hb h => hpostR vs m m₁ m₂ x hlen hb h) hleak
  have hv' := (hv.recordCalls (d := 3) (skip := []) .abi hlc hp hd
    (syms_of_noIcall (noIcall_of_sideAll hs)) (FrameAbi.abi.stackMono hk (by omega_using []) hsat')).framedL .abi hlc hk hsat'
  refine ⟨hv', ?_⟩
  exact shared_ok hF hF' hSW hv' (sideAll_recorded hs)
    (Nat.le_trans (Nat.mul_le_mul_left 16 (depth_recorded (Nat.le_refl _))) (by omega_using [hd]))
    hk hl hpre hpost hpostR hleak hsat hr hrb

open VG.Spec.Sha3 (bytesAt)

/-- `keyGen_ok`'s cleanup and contract, for any code `c` the tree code
shares: with the addresses of `f :: fs` in the entry frame. -/
theorem keyGen_gen {p : Params} {f : String} {fs : List String} {c : Prog isa} {F : Nat}
    (hF : frameDS (f :: fs).length 0 = F) (hF' : F < 4096) (hSW : 128 + F ≤ wiped)
    (hv : Verified target c (keyGenContract p abi 48))
    (hs : sideAll (fun i => !i.writesDit) c = true) (hd : 16 * c.aarch64Depth ≤ 48) (hp : Impl.Frame.AArch64.plain c .rust true = true)
    (hsat : ∃ s, (keyGenContract p abi (wiped + 16)).pre s) (name inner : String) :
    VerifiedScrubbed target (shared 0 (f :: fs) name (atDepth (some inner) (recorded c)))
      (keyGenContract p (abi.withFns (f :: fs)) (wiped + 16)) 0 := by
  unfold keyGenContract at hv hsat ⊢
  refine And.right <| recorded_ok (F := F) hF hF' (by simp only [extra]; omega_using [hSW]) hv hs hd hp
    (Nat.le_of_ble_eq_true rfl) rfl ?_ ?_ ?_ ?_ hsat rfl (by decide)
  · intro vs m₁ m₂ hlen _ h
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h
  · intro vs m₁ m₂ m' x hlen hb h
    match_len vs, hlen with
    | [seeds, sk, pk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      change (_, _) = keyGenInternal p (chunk (bytesAt m₂ seeds (3 * p.n)) p.n 0)
        (chunk (bytesAt m₂ seeds (3 * p.n)) p.n 1) (chunk (bytesAt m₂ seeds (3 * p.n)) p.n 2)
      rw [e]
      exact h
  · intro vs m m₁ m₂ x hlen hb h
    match_len vs, hlen with
    | [seeds, sk, pk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show (bytesAt m₂ sk p.skLen, bytesAt m₂ pk p.pkLen) = _
      rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h
  · intro vs m₁ m₂ hlen hb
    match_len vs, hlen with
    | [seeds, sk, pk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      exact congrArg (fun s => leakBytes (keyGenInternal p (chunk s p.n 0) (chunk s p.n 1) (chunk s p.n 2)).2) e.symm

theorem keyGen_ok {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    VerifiedScrubbed target (keyGenShared p (fnsOf p T set) set)
      (keyGenContract p (abi.withFns [(fnsOf p T set).t4name]) 224) 0 := by
  have hv := KeyGen.keyGen_verified (.inl hp) (KeyGen.xmssV hp T set) (KeyGen.xmss_depth hp T set)
    (TreeBase.prepOk_shake hp.shake) KeyGen.prepCT_shake
  obtain ⟨hs, hd⟩ := KeyGen.keyGen_side hp T set
  unfold keyGenShared
  refine keyGen_gen (F := 32) ?_ (by decide) (by decide) hv hs (by omega) (KeyGen.keyGen_plain hp T set) ⟨KeyGen.kgSat p, ?_⟩ _ _
  · rfl
  · change (keyGenContract p abi 224).pre _
    sig_pre [keyGenContract, keyGenSig, AArch64.abi, VG.AArch64.argRegs, KeyGen.kgSat]
    sig_and_intros
    all_goals first | rfl | (apply Region.disjoint_of_sep; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) |
      (rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem sign_direct {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Verified target (Impl.SlhDsa.AArch64.Shake.sign p (fnsOf p T set)) (signContract p abi 64) :=
  Sign.sign_verified (.inl hp) (VG.Proof.SlhDsa.X86_64.VerifyTop.S6.parS hp) (Sign.Shake6.lp hp)
    (kperm T.sha3) (kperm_callee T.sha3).symm rfl (KeyGen.xmssV hp T set) (KeyGen.xmss_depth hp T set)
    (Sign.forsV hp T set) (Sign.fors_depth hp.shake T set)

/-- `sign_ok`'s cleanup and contract, for any code `c` the tree code
shares: with the addresses of `f :: fs` in the entry frame. -/
theorem sign_gen {p : Params} {f : String} {fs : List String} {c : Prog isa} {F : Nat}
    (hF : frameDS (f :: fs).length 0 = F) (hF' : F < 4096) (hSW : 144 + F ≤ wiped)
    (hv : Verified target c (signContract p abi 64))
    (hs : sideAll (fun i => !i.writesDit) c = true) (hd : 16 * c.aarch64Depth ≤ 64) (hp : Impl.Frame.AArch64.plain c .rust true = true)
    (hsat : ∃ s, (signContract p abi (wiped + 16)).pre s) (name inner : String) :
    Verified target (recorded c) (signContract p abi 128) ∧
      VerifiedScrubbed target (shared 32 (f :: fs) name (atDepth (some inner) (recorded c)))
        (signContract p (abi.withFns (f :: fs)) (wiped + 16)) 32 := by
  unfold signContract at hv hsat ⊢
  refine recorded_ok (F := F) hF hF' (by simp only [extra]; omega_using [hSW]) hv hs hd hp
    (Nat.le_of_ble_eq_true rfl) rfl ?_ ?_ ?_ ?_ hsat rfl (by decide)
  · intro vs m₁ m₂ hlen _ h
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h
  · intro vs m₁ m₂ m' x hlen hb h
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e0 := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      have e1 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1
      have e2 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1
      have e3 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
      have e4 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1
      change match formatMessage (bytesAt m₂ ctx cl.toNat) (bytesAt m₂ msg ml.toNat) with
        | none => x = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m₂ sig p.sigLen
        | some M' => x = 1 ∧ bytesAt m' sig p.sigLen = signInternal p M' (bytesAt m₂ sk p.skLen) (bytesAt m₂ rnd p.n)
      rw [e0, e1, e2, e3, e4]
      exact h
  · intro vs m m₁ m₂ x hlen hb h
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e4 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1
      change match formatMessage (bytesAt m ctx cl.toNat) (bytesAt m msg ml.toNat) with
        | none => x = 2 ∧ bytesAt m₂ sig p.sigLen = bytesAt m sig p.sigLen
        | some M' => x = 1 ∧ bytesAt m₂ sig p.sigLen = signInternal p M' (bytesAt m sk p.skLen) (bytesAt m rnd p.n)
      rw [e4]
      exact h
  · intro vs m₁ m₂ hlen hb
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e0 := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      have e1 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1
      have e2 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1
      have e3 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
      change signMessageLeak p (bytesAt m₁ sk p.skLen) (bytesAt m₁ msg ml.toNat)
        (bytesAt m₁ ctx cl.toNat) (bytesAt m₁ rnd p.n) =
        signMessageLeak p (bytesAt m₂ sk p.skLen) (bytesAt m₂ msg ml.toNat)
        (bytesAt m₂ ctx cl.toNat) (bytesAt m₂ rnd p.n)
      rw [e0, e1, e2, e3]

theorem sign_sat {p : Params} (hp : Shake6 p) : ∃ s, (signContract p abi 224).pre s := by
  refine ⟨Sign.sgSat p, ?_⟩
  sig_pre [signContract, signSig, AArch64.abi, VG.AArch64.argRegs, Sign.sgSat]
  sig_and_intros
  all_goals first | rfl | (apply Region.disjoint_of_sep; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) |
    (rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Signing with its frame records, and as emitted. -/
theorem sign_both {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Verified target (recorded (Impl.SlhDsa.AArch64.Shake.sign p (fnsOf p T set))) (signContract p abi 128) ∧
      VerifiedScrubbed target (signShared p (fnsOf p T set) set)
        (signContract p (abi.withFns (targets (fnsOf p T set))) 224) 32 := by
  obtain ⟨hs, hd⟩ := Sign.sign_side hp T set
  unfold signShared targets
  exact sign_gen (F := 48) (by change frameDS 3 0 = 48; decide) (by decide) (by decide) (sign_direct hp T set) hs (by omega)
    (Sign.sign_plain hp T set) (sign_sat hp) _ _

theorem sign_ok {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    VerifiedScrubbed target (signShared p (fnsOf p T set) set)
      (signContract p (abi.withFns (targets (fnsOf p T set))) 224) 32 :=
  (sign_both hp T set).2

/-- `verify_ok`'s cleanup and contract, for any code `c` the tree code
shares: with the addresses of `f :: fs` in the entry frame. -/
theorem verify_gen {p : Params} {inner : Option String} {f : String} {fs : List String} {c : Prog isa} {F : Nat}
    (hF : frameDS (f :: fs).length 0 = F) (hF' : F < 4096) (hSW : 128 + extra inner + F ≤ wiped)
    (hv : Verified target c (verifyContract p abi 64))
    (hs : sideAll (fun i => !i.writesDit) c = true) (hd : 16 * c.aarch64Depth ≤ 64) (hp : Impl.Frame.AArch64.plain c .rust true = true)
    (hsat : ∃ s, (verifyContract p abi 224).pre s) (name : String) :
    VerifiedScrubbed target (shared 32 (f :: fs) name (atDepth inner (recorded c)))
      (verifyContract p (abi.withFns (f :: fs)) 224) 32 := by
  unfold verifyContract at hv hsat ⊢
  refine And.right <| recorded_ok (inner := inner) (stack := 64) (F := F) hF hF' hSW hv hs hd hp
    (Nat.le_of_ble_eq_true rfl) rfl ?_ ?_ ?_ ?_ hsat rfl (by decide)
  · intro vs m₁ m₂ hlen _ h
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h
  · intro vs m₁ m₂ m' x hlen hb h
    match_len vs, hlen with
    | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
      simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e0 := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      have e1 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1
      have e2 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1
      have e3 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
      change x = (if Spec.SlhDsa.verify p (bytesAt m₂ msg ml.toNat) (bytesAt m₂ sig sl.toNat)
        (bytesAt m₂ ctx cl.toNat) (bytesAt m₂ pk p.pkLen) then 1 else 0)
      rw [e0, e1, e2, e3]
      exact h
  · intro vs m m₁ m₂ x hlen _ h
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h
  · intro vs m₁ m₂ hlen hb
    match_len vs, hlen with
    | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
      simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e0 := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      have e1 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1
      have e2 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1
      have e3 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
      change leakBytes (bytesAt m₁ pk p.pkLen ++ bytesAt m₁ msg ml.toNat ++ bytesAt m₁ ctx cl.toNat ++
        bytesAt m₁ sig sl.toNat) =
        leakBytes (bytesAt m₂ pk p.pkLen ++ bytesAt m₂ msg ml.toNat ++ bytesAt m₂ ctx cl.toNat ++
        bytesAt m₂ sig sl.toNat)
      rw [e0, e1, e2, e3]

theorem verify_ok {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    VerifiedScrubbed target (verifyShared p (fnsOf p T set) (VerifyTop.vfnsOf T set) set)
      (verifyContract p (abi.withFns (targets (fnsOf p T set) ++ [(fnsOf p T set).t1name])) 224) 32 := by
  have hv := VerifyTop.verify_verified hp (f := fnsOf p T set) (kperm T.sha3) (kperm_callee T.sha3).symm
    T (T.code_eq hp.shake).symm (T.t1_eq hp.shake).symm (VerifyTop.vfnsOf T set) rfl
  obtain ⟨hs, hd⟩ := VerifyTop.verify_side hp T set
  unfold verifyShared targets
  refine verify_gen (F := 48) (by change frameDS 4 0 = 48; decide) (by decide) (by simp only [extra]; decide) hv hs (by omega)
    (VerifyTop.verify_plain hp T set) ⟨VerifyTop.verifySat p, ?_⟩ _
  change (verifyContract p abi 224).pre _
  sig_pre [verifyContract, verifySig, AArch64.abi, VG.AArch64.argRegs, VerifyTop.verifySat]
  sig_and_intros
  all_goals first | rfl | (apply Region.disjoint_of_sep; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) |
    (rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- `det_ok`'s cleanup and contract, for any code `c` the tree code shares:
with the addresses of `f :: fs` in the entry frame. -/
theorem det_gen {p : Params} {f : String} {fs : List String} {c : Prog isa} {F : Nat}
    (hF : frameDS (f :: fs).length 0 = F) (hF' : F < 4096) (hSW : 144 + F ≤ wiped)
    (hv : Verified target c (signDeterministicContract p abi 144))
    (hs : sideAll (fun i => !i.writesDit) c = true) (hd : 16 * c.aarch64Depth ≤ 144)
    (hsat : ∃ s, (signDeterministicContract p abi (wiped + 16)).pre s) (name : String) :
    VerifiedScrubbed target (shared 32 (f :: fs) name (atDepth none c))
      (signDeterministicContract p (abi.withFns (f :: fs)) (wiped + 16)) 32 := by
  unfold signDeterministicContract at hv hsat ⊢
  refine shared_ok (inner := none) (F := F) hF hF' hSW hv hs hd
    (Nat.le_of_ble_eq_true rfl) rfl ?_ ?_ ?_ ?_ hsat rfl (by decide)
  · intro vs m₁ m₂ hlen _ h
    match_len vs, hlen with
    | [_, _, _, _, _, _, _], _ => exact h
  · intro vs m₁ m₂ m' x hlen hb h
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e0 := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      have e1 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1
      have e2 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1
      have e3 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
      change match formatMessage (bytesAt m₂ ctx cl.toNat) (bytesAt m₂ msg ml.toNat) with
        | none => x = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m₂ sig p.sigLen
        | some M' => x = 1 ∧ bytesAt m' sig p.sigLen = signInternal p M' (bytesAt m₂ sk p.skLen) (skPkSeed p (bytesAt m₂ sk p.skLen))
      rw [e0, e1, e2, e3]
      exact h
  · intro vs m m₁ m₂ x hlen hb h
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e3 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
      change match formatMessage (bytesAt m ctx cl.toNat) (bytesAt m msg ml.toNat) with
        | none => x = 2 ∧ bytesAt m₂ sig p.sigLen = bytesAt m sig p.sigLen
        | some M' => x = 1 ∧ bytesAt m₂ sig p.sigLen = signInternal p M' (bytesAt m sk p.skLen) (skPkSeed p (bytesAt m sk p.skLen))
      rw [e3]
      exact h
  · intro vs m₁ m₂ hlen hb
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e0 := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      have e1 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1
      have e2 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1
      change signMessageLeak p (bytesAt m₁ sk p.skLen) (bytesAt m₁ msg ml.toNat)
        (bytesAt m₁ ctx cl.toNat) (skPkSeed p (bytesAt m₁ sk p.skLen)) =
        signMessageLeak p (bytesAt m₂ sk p.skLen) (bytesAt m₂ msg ml.toNat)
        (bytesAt m₂ ctx cl.toNat) (skPkSeed p (bytesAt m₂ sk p.skLen))
      rw [e0, e1, e2]

/-- `det_gen` of deterministic signing's body, over signing with its frame records. -/
theorem det_body {p : Params} {f : String} {fs : List String} {c : Prog isa} {F : Nat}
    (hp : KeyGen.Set7 p) (hF : frameDS (f :: fs).length 0 = F) (hF' : F < 4096) (hSW : 144 + F ≤ wiped)
    (hv : Verified target (recorded c) (signContract p abi 128))
    (hs : sideAll (fun i => !i.writesDit) c = true) (hd : c.aarch64Depth ≤ 4)
    (hsat : ∃ s, (signDeterministicContract p abi (wiped + 16)).pre s) (inner name : String) :
    VerifiedScrubbed target (shared 32 (f :: fs) name (signDetBody p inner (recorded c)))
      (signDeterministicContract p (abi.withFns (f :: fs)) (wiped + 16)) 32 := by
  have hdep : (recorded c).aarch64Depth ≤ 8 := depth_recorded hd
  refine det_gen (c := signDetBody p inner (recorded c)) hF hF' hSW (SignDet.signDet_verified hp hv hdep) ?_ ?_ hsat name
  · exact (sideAll_framed _).trans (Bool.and_eq_true_iff.mpr ⟨rfl, sideAll_recorded hs⟩)
  · rw [signDetBody, depth_framed]
    exact Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.zero_le _, hdep⟩) 1)

theorem det_ok {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    VerifiedScrubbed target (detShared p (fnsOf p T set) set)
      (signDeterministicContract p (abi.withFns (targets (fnsOf p T set))) 224) 32 := by
  obtain ⟨hs, hd⟩ := Sign.sign_side hp T set
  unfold detShared targets
  refine det_body (F := 48) (.inl hp) (by change frameDS 3 0 = 48; decide) (by decide) (by decide) (sign_both hp T set).1 hs hd
    ⟨SignDet.dgSat p, ?_⟩ _ _
  change (signDeterministicContract p abi 224).pre _
  sig_pre [signDeterministicContract, signDeterministicSig, AArch64.abi, VG.AArch64.argRegs, SignDet.dgSat]
  sig_and_intros
  all_goals first | rfl | (apply Region.disjoint_of_sep; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) |
    (rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem spSafe (c : Prog isa) : c.all (fun i => !isa.writesSp i) = true :=
  Code.all_of_forall (fun _ => rfl) _

end VG.Proof.SlhDsa.AArch64.Shared
