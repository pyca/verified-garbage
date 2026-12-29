module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignCT
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignHash
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.LitHidden
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Lit
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
import VerifiedGarbage.Proof.Framework.RISCV64.ScrubCall
import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
import VerifiedGarbage.Proof.Framework.RISCV64.CallRa
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
meta import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Lit
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved

/-!
# SLH-DSA (SHAKE) on RISC-V: signing, and without secret residue

The SHAKE parameter sets' signing (`signShake_verified`): the body with
the hashes of `M′` through the sponge (`SignHash.lean`), in one run and in
two (`Sponge.hashM_ct`), against `signContract` with 1168 bytes of stack, the
sponge functions' frames; then the function as emitted, with its cleanup
(`sign128s_scrubbed`, …, what the registrations bind).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Proof.SlhDsa.RISCV64.Sponge (argVal HashIn HashPub hashM_ct)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (Arg)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar S6)
open VG.Proof.SlhDsa.RISCV64.KeyGen (Sets4)

/-- The SHAKE parameter sets registered on RISC-V. -/
abbrev Shake3 (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s

theorem Shake3.sets4 {p : Params} (h : Shake3 p) : Sets4 p := by
  rcases h with h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]

theorem sgOk_shake {p : Params} (hp : Shake3 p) (set : String) : SgOk p (Fn.shakeFns p set) := by
  have hf : p.family = .shake := by rcases hp with rfl | rfl | rfl <;> rfl
  have hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32 := by rcases hp with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, prepOk_shake hf set, prepCT_shake p set⟩
  · exact S6.par (by rcases hp with h | h | h <;> simp [S6, h])
  · rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, .inl rfl⟩
  · rcases hp with rfl | rfl | rfl <;> decide
  · rcases hp with rfl | rfl | rfl <;> (unfold ForsSign.AsN; decide)
  · show Verified RISCV64.target (Thash4.thash 4 p.n) (thash4Contract (famOf p) 4 p.n)
    rw [famOf_shake hf]; exact thash_verified 4 p.n (.inr rfl) hn
  · exact Nat.le_of_eq (thash_sdepth 4 p.n (.inr rfl) hn)
  · show Verified RISCV64.target (Thash4.thash 1 p.n) (thash4Contract (famOf p) 1 p.n)
    rw [famOf_shake hf]; exact thash_verified 1 p.n (.inl rfl) hn
  · exact Nat.le_of_eq (thash_sdepth 1 p.n (.inl rfl) hn)

section
variable {p : Params}

/-- Two runs' hashes agree on their pointers and lengths. -/
theorem hashPub {σ₁ σ₂ a b : State} (hE : PubE σ₁ σ₂) (ra : HRegs σ₁ a) (rb : HRegs σ₂ b) (esp : a.sp = b.sp)
    {xs : List Arg} {dst : Arg} (hx : ∀ x ∈ xs, argVal a x = argVal b x) (hd : argVal a dst = argVal b dst) :
    HashPub a b xs dst :=
  ⟨esp, by rw [ra.s3, rb.s3, hE.regs .a1 (by decide)], by rw [ra.s4, rb.s4, hE.regs .a2 (by decide)],
    by rw [ra.s5, rb.s5, hE.regs .a3 (by decide)], by rw [ra.s6, rb.s6, hE.regs .a4 (by decide)], hx, hd⟩

theorem body_ct_shake (hp : Shake3 p) {set : String} {σ₁ σ₂ : State} (hK₁ : SG p 1168 σ₁) (hK₂ : SG p 1168 σ₂)
    (hE : PubE σ₁ σ₂) (h4 : (σ₁.gpr .a4).toNat < 256) :
    RelCT isa (fun a b => Only [.t0] σ₁ a ∧ Only [.t0] σ₂ b) (Shake.signBody p (Fn.shakeFns p set))
      fun _ _ => True := by
  have h := sgOk_shake hp set
  have hz := h.sz
  have hn := hz.n32
  have hs : p.family = .shake := by rcases hp with rfl | rfl | rfl <;> rfl
  have hm := h.vp.m64
  have e6 : σ₁.gpr .a6 = σ₂.gpr .a6 := hE.regs .a6 (by decide)
  have e7 : σ₁.gpr .a7 = σ₂.gpr .a7 := hE.regs .a7 (by decide)
  have hscr : ∀ {a b : State}, Ctx p 1168 σ₁ a → Ctx p 1168 σ₂ b → ∀ o, argVal a (.scr o) = argVal b (.scr o) :=
    fun ca cb o => by simp only [argVal, ca.s2, cb.s2, e7]
  have hsp : ∀ {a b : State}, Ctx p 1168 σ₁ a → Ctx p 1168 σ₂ b → a.sp = b.sp :=
    fun ca cb => by rw [ca.sp, cb.sp, hE.sp]
  refine bodyWith_ct hp.sets4 h (by decide) hK₁ hK₂ hE h4
    (fun _ _ hK _ c r => hashR_ok hz hs (by decide) hK c r)
    (fun _ _ hK _ c r R => WP.mono (hashD_ok hz hs hm (by decide) hK c r R) fun _ ⟨c', _, R', D'⟩ => ⟨c', R', D'⟩)
    ?_ ?_
  · exact hashM_ct p hn (S := σ₁.gpr .a7) fun a b ⟨⟨ca, ra⟩, ⟨cb, rb⟩⟩ =>
      ⟨hashInR hz (by decide) hK₁ ca ra, by rw [e7]; exact hashInR hz (by decide) hK₂ cb rb,
        hashPub hE ra rb (hsp ca cb) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hscr ca cb _
          · show a.gpr .s7 = b.gpr .s7; rw [ra.s7, rb.s7, hE.regs .a5 (by decide)])
          (by show a.gpr .s8 = b.gpr .s8; rw [ca.s8, cb.s8, e6])⟩
  · exact hashM_ct p hn (S := σ₁.gpr .a7) fun a b ⟨⟨ca, ra, _⟩, ⟨cb, rb, _⟩⟩ =>
      ⟨hashInD hz hm (by decide) hK₁ ca ra, by rw [e7]; exact hashInD hz hm (by decide) hK₂ cb rb,
        hashPub hE ra rb (hsp ca cb) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · show a.gpr .s8 = b.gpr .s8; rw [ca.s8, cb.s8, e6]
          · exact hscr ca cb _
          · exact hscr ca cb _) (hscr ca cb _)⟩

/-- `vg_slhdsa_shake_*_sign` for a SHAKE parameter set registered on RISC-V
meets `signContract` with 1168 bytes of stack in constant time. -/
theorem signShake_verified (hp : Shake3 p) (set : String) :
    Verified RISCV64.target (Shake.sign p (Fn.shakeFns p set)) (signContract p RISCV64.abi 1168) := by
  have h := sgOk_shake hp set
  have hz := h.sz
  have hs : p.family = .shake := by rcases hp with rfl | rfl | rfl <;> rfl
  have hm := h.vp.m64
  exact signWith_verified (sg_implies1168 (sg_sat1168 hz (by rcases hp with rfl | rfl | rfl <;> decide)))
    (fun σ s hK _ hs' => bodyWith_ok h (by decide) hK hs'
      (fun _ c r => hashR_ok hz hs (by decide) hK c r)
      (fun _ c r R => WP.mono (hashD_ok hz hs hm (by decide) hK c r R) fun _ ⟨c', _, R', D'⟩ => ⟨c', R', D'⟩))
    fun _ _ hK₁ hK₂ hE h4 => body_ct_shake hp hK₁ hK₂ hE h4

end

/-! ## Without secret residue -/

theorem signOut (p : Params) (stack : Nat) :
    VG.RISCV64.Scrub.PostOut (signContract p RISCV64.abi stack) ((signSig p).retBits 64) :=
  VG.RISCV64.Scrub.postOut_of_local VG.RISCV64.Scrub.ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      revert h
      show (match formatMessage (bytesAt m ctx ((ArgWord.int RISCV64.abi.ptrBits).ofRaw cl).toNat)
          (bytesAt m msg ((ArgWord.int RISCV64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ bytesAt m₁ sig p.sigLen = bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ bytesAt m₁ sig p.sigLen = signInternal p M' (bytesAt m sk p.skLen)
            (bytesAt m rnd p.n)) → match formatMessage (bytesAt m ctx ((ArgWord.int RISCV64.abi.ptrBits).ofRaw cl).toNat)
          (bytesAt m msg ((ArgWord.int RISCV64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ bytesAt m₂ sig p.sigLen = bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ bytesAt m₂ sig p.sigLen = signInternal p M' (bytesAt m sk p.skLen)
            (bytesAt m rnd p.n)
      rw [e]
      exact id

/-- Signing's code `c` called in a frame that keeps `ra` (`callRa`), as
signing as emitted runs it: with 16 more bytes of stack. -/
theorem signCall_verified {p : Params} {c : Prog isa} {stack : Nat}
    (hv : Verified RISCV64.target c (signContract p RISCV64.abi stack)) (hd : sdepth c ≤ stack)
    (hsat : ∃ s, (signContract p RISCV64.abi (stack + 16)).pre s) (name : String) :
    Verified RISCV64.target (Impl.CallRa.RISCV64.callRa name c) (signContract p RISCV64.abi (stack + 16)) := by
  unfold signContract at hv hsat ⊢
  refine Verified.callRa hv (Nat.le_of_ble_eq_true rfl) rfl hd ?_ ?_ ?_ hsat ?_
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
      revert h
      show (match formatMessage (bytesAt m₁ ctx cl.toNat)
          (bytesAt m₁ msg ml.toNat) with
        | none => x = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m₁ sig p.sigLen
        | some M' => x = 1 ∧ bytesAt m' sig p.sigLen = signInternal p M' (bytesAt m₁ sk p.skLen)
            (bytesAt m₁ rnd p.n)) → match formatMessage (bytesAt m₂ ctx cl.toNat)
          (bytesAt m₂ msg ml.toNat) with
        | none => x = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m₂ sig p.sigLen
        | some M' => x = 1 ∧ bytesAt m' sig p.sigLen = signInternal p M' (bytesAt m₂ sk p.skLen)
            (bytesAt m₂ rnd p.n)
      rw [e0, e1, e2, e3, e4]
      exact id
  · intro vs m m₁ m₂ x hlen hb h
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e4 := KeyGen.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      revert h
      show (match formatMessage (bytesAt m ctx cl.toNat)
          (bytesAt m msg ml.toNat) with
        | none => x = 2 ∧ bytesAt m₁ sig p.sigLen = bytesAt m sig p.sigLen
        | some M' => x = 1 ∧ bytesAt m₁ sig p.sigLen = signInternal p M' (bytesAt m sk p.skLen)
            (bytesAt m rnd p.n)) → match formatMessage (bytesAt m ctx cl.toNat)
          (bytesAt m msg ml.toNat) with
        | none => x = 2 ∧ bytesAt m₂ sig p.sigLen = bytesAt m sig p.sigLen
        | some M' => x = 1 ∧ bytesAt m₂ sig p.sigLen = signInternal p M' (bytesAt m sk p.skLen)
            (bytesAt m rnd p.n)
      rw [e4]
      exact id
  · intro vs m₁ m₂ hlen hb
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e0 := KeyGen.bytesAt_of (Nat.le_refl _) hb.1
      have e1 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1
      have e2 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1
      have e3 := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
      show signMessageLeak p (bytesAt m₁ sk p.skLen) (bytesAt m₁ msg ml.toNat)
        (bytesAt m₁ ctx cl.toNat) (bytesAt m₁ rnd p.n) =
        signMessageLeak p (bytesAt m₂ sk p.skLen) (bytesAt m₂ msg ml.toNat)
        (bytesAt m₂ ctx cl.toNat) (bytesAt m₂ rnd p.n)
      rw [e0, e1, e2, e3]

/-- The stack code needs, from the cleanup's check of it. -/
theorem sdepth_le {c : Prog isa} {W : Nat} (h : VG.RISCV64.Scrub.scrubSide c W 32 [] = true) : sdepth c ≤ W := by
  rw [sdepth_eq]; exact (VG.RISCV64.Scrub.of_scrubSide h).1

open VG.RISCV64.Scrub in
/-- What `framedScrubbedAll` needs of the code of signing with the functions `F`, of `sign`, which calls it, and
of `sign_deterministic` (`SignDet.lean`), which does too. -/
structure Sides (p : Params) (F : Shake.Fns) : Prop where
  core : scrubSide (Shake.sign p F) 1168 32 [] = true
  sign : scrubSide (Impl.CallRa.RISCV64.callRa F.signName (Shake.sign p F)) 1184 32 [] = true
  signDet : scrubSide (Impl.SlhDsa.RISCV64.Fn.signDetBody p F.signName (Shake.sign p F)) 1184 32 [] = true

/-- `Sides` of each parameter set: one kernel evaluation (`lit_decide_all`), which walks the code that they
share once. -/
theorem sides :
    Sides shake_128s (Fn.shakeFns shake_128s "128s") ∧ Sides shake_128f (Fn.shakeFns shake_128f "128f") ∧
      Sides shake_256s (Fn.shakeFns shake_256s "256s") := by
  lit_decide_all

open VG.RISCV64.Scrub in
theorem sign128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.sign shake_128s (Fn.shakeFns shake_128s "128s"))
      (signShake_128sApi.contract RISCV64.abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := signShake_128sApi)
    { code := Impl.CallRa.RISCV64.callRa (Fn.shakeFns shake_128s "128s").signName (Shake.sign shake_128s (Fn.shakeFns shake_128s "128s"))
      contract := signShake_128sApi.contract RISCV64.abi 1184
      verified := signCall_verified (signShake_verified (.inl rfl) _)
        (sdepth_le sides.1.core)
        (by frame_sat) _ }
    (signOut _ 1184) sides.1.sign
    (hsat := by frame_sat)

open VG.RISCV64.Scrub in
theorem sign128f_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.sign shake_128f (Fn.shakeFns shake_128f "128f"))
      (signShake_128fApi.contract RISCV64.abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := signShake_128fApi)
    { code := Impl.CallRa.RISCV64.callRa (Fn.shakeFns shake_128f "128f").signName (Shake.sign shake_128f (Fn.shakeFns shake_128f "128f"))
      contract := signShake_128fApi.contract RISCV64.abi 1184
      verified := signCall_verified (signShake_verified (.inr (.inl rfl)) _)
        (sdepth_le sides.2.1.core)
        (by frame_sat) _ }
    (signOut _ 1184) sides.2.1.sign
    (hsat := by frame_sat)

open VG.RISCV64.Scrub in
theorem sign256s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.sign shake_256s (Fn.shakeFns shake_256s "256s"))
      (signShake_256sApi.contract RISCV64.abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := signShake_256sApi)
    { code := Impl.CallRa.RISCV64.callRa (Fn.shakeFns shake_256s "256s").signName (Shake.sign shake_256s (Fn.shakeFns shake_256s "256s"))
      contract := signShake_256sApi.contract RISCV64.abi 1184
      verified := signCall_verified (signShake_verified (.inr (.inr rfl)) _)
        (sdepth_le sides.2.2.core)
        (by frame_sat) _ }
    (signOut _ 1184) sides.2.2.sign
    (hsat := by frame_sat)

end VG.Proof.SlhDsa.RISCV64.Sign
