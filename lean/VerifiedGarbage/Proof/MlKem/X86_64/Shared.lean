module

public import VerifiedGarbage.Proof.MlKem.X86_64.KemScrub
public import VerifiedGarbage.Proof.MlKem.X86_64.MatrixScrub
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
public import VerifiedGarbage.Proof.Framework.X86_64.InRecord
import VerifiedGarbage.Proof.Framework.FillCode
import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.ScrubVclear

/-! # ML-KEM on x86-64: code shared by permutations

The functions over an implementation of `vg_mlkem_sample_ntt4` whose entry
fills the slots of its permutation's sponge functions and calls the code
that implementations differing only in their permutation share
(`Impl.MlKem.X86_64.Fn.entry`): the shared code is the implementation's own
with the sponge functions called through the slots (`Slotted`), so its proof
is that of the code calling them by name with their addresses in `r11`
(`Callee4.lea`). -/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Shared

open VG.X86_64 VG.X86_64.Scrub
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Impl.MlKem.X86_64 (Callee4)
open Impl.Sha3.X86_64.Stream (absorbVia padVia squeezeVia spongeNames)
open VG.Spec.Sha3 (bytesAt)

/-! ## The implementation, calling the sponge functions with their addresses in `r11` -/

/-- `v`, calling the sponge functions as the calls through the slots reach
them (`Callee4.lea`): its proofs are those of the shared code. -/
def _root_.VG.Proof.MlKem.X86_64.Sample4Impl.lea (v : Sample4Impl) : Sample4Impl :=
  { v with
    callee := v.callee.lea
    keccak := v.keccak.lea
    hkeccak := congrArg (fun K => { K with via := Impl.Sha3.X86_64.Stream.SpongeVia.lea }) v.hkeccak }

/-! ## Each function as emitted through its entry -/

/-- What the cleanup needs of code over a stub that fills to `b`, as `calleeSide`. -/
theorem calleeSide_of_stubSide {ks k : Nat} {n : String → Nat} {a b : Prog isa} {stack : Nat}
    (hf : Fill k n a b) (hks : ks ≤ k) (ha : stubSide a ks n stack [] = true) : calleeSide b k stack = true := by
  obtain ⟨hd, hi⟩ := fill_facts hf ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hd, hf.side (side_mono hks ha.1.2)⟩, hi⟩

/-- `w c`, run through its entry (`Fn.entry .slots`), meets its contract with the
stack of the entry's frame more and the addresses of the sponge functions
public, from the proof of the code calling them by name (`Callee4.lea`). -/
theorem entry_scrubbed {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (v : VecLevel) (c : Callee4) (name : String) (w : Callee4 → Prog isa)
    (h : Verified target (w c.lea) (sig.contract abi pre post wa 56 leak))
    (hc : Slotted (slotsOf c) 0 (w c.lea) (w c.slots))
    (hsp : (w c.lea).all (fun i => !isa.writesSp i) = true) (hside : calleeSide (w c.lea) v.level 56 = true)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hln : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16) leak).pre s)
    (hleak : LeakLocalP pre leak) (hrb : sig.retBits 64 = 32 := by rfl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.entry .slots v c name w)
      (sig.contract (abi.withFns (spongeNames c.keccak)) pre post wa (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16) leak) 32 :=
  goVerifiedScrubbedSlottedRCall (stack := 56) (bytes := Impl.MlKem.X86_64.Fn.slotBytes) (j := 0) (name := name)
    (x := "vg_keccak_absorb_scratch" ++ c.keccak.suffix)
    (xs := ["vg_keccak_pad_scratch" ++ c.keccak.suffix, "vg_keccak_squeeze_scratch" ++ c.keccak.suffix])
    v h hc hsp hside hk hln ⟨Nat.le_refl _, by decide, by decide⟩ (by decide) hpre hpost hpostOut hsat hleak hrb

/-! ## What the contracts read of memory, only in their buffers -/

/-- A buffer wiped from one memory on entry is from another that agrees on it. -/
theorem wiped_pre {w : Nat} {m₁ m₂ m' : Mem} {p : Addr} {len : Nat}
    (hb : ∀ a, Region.Contains ⟨p, len⟩ a 1 → m₁ a = m₂ a) (h : Scrubbed.Wiped w m₁ m' p len) :
    Scrubbed.Wiped w m₂ m' p len :=
  h.congr (fun i hi => (hb _ (by
    simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    have := Nat.mod_le i (2 ^ 64)
    omega_using [this, hi])).symm) fun _ _ => rfl

/-! ### `vg_mlkem768_encaps` -/

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encapsS_wiped (v : Sample4Impl) (z : ZeroizeImpl)
    (hc : Slotted (slotsOf v.callee) 0 (Impl.MlKem.X86_64.encapsW v.callee.lea v.suffix z.name z.code)
      (Impl.MlKem.X86_64.encapsW v.callee.slots v.suffix z.name z.code)) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsE .slots (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsContract (abi.withFns (spongeNames v.callee.keccak)) (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16)
        (Impl.MlKem.X86_64.wipedEnc768 v.callee)) 32 := by
  have hside : calleeSide (Impl.MlKem.X86_64.encapsW v.callee.lea v.suffix z.name z.code) (level v z).level 56 = true := by
    rcases wipedEnc768_cases v.callee with e | e
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.encaps) (z_side v.lea z)) (Nat.zero_le _) stub_r8z
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.encaps) (z_side v.lea z)) (Nat.zero_le _) stub_r8
  refine entry_scrubbed (level v z) v.callee _ (fun c => Impl.MlKem.X86_64.encapsW c v.suffix z.name z.code)
    (Proof.MlKem.X86_64.encapsW_scrubbed v.lea z) hc (Proof.MlKem.X86_64.encapsW_spSafe v.lea z) hside
    (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro vs m₁ m₂ hl _ _
    obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
    trivial
  · intro vs m₁ m₂ m' r hl _ hb h
    obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
    simp only [Spec.MlKem.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m₁ m' r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m₂ m' r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe5, Scrubbed.encapsPost] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, wiped_pre hb.2.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.1 (by decide) (n := 1184) (by decide),
      ← bytesAt_agree0 hb.2.1 (by decide) (n := 32) (by decide)]
    exact h1
  · intro vs m m₁ m₂ r hl _ hb h
    obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
    simp only [Spec.MlKem.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m m₁ r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe5, Scrubbed.encapsPost] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide),
      ← bytesAt_agree0 hb.2.2.2.1 (by decide) (n := 1088) (by decide)]
    exact h1
  · exact ⟨encapsSat 1184 1088 26624, by
      sig_pre [Spec.MlKem.encapsSig, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)⟩
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
    simp only [Spec.MlKem.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    show Spec.MlKem.leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem768 (bytesAt m₁ a 1184)) =
      Spec.MlKem.leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem768 (bytesAt m₂ a 1184))
    rw [bytesAt_agree0 hb.1 (by decide) (n := 1184) (by decide)]


/-! ### `vg_mlkem1024_encaps_h` -/

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encapsH1024S_wiped (v : Sample4Impl) (z : ZeroizeImpl)
    (hc : Slotted (slotsOf v.callee) 0 (Impl.MlKem.X86_64.encapsH1024W v.callee.lea v.suffix z.name z.code)
      (Impl.MlKem.X86_64.encapsH1024W v.callee.slots v.suffix z.name z.code)) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH1024E .slots (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsH1024Contract (abi.withFns (spongeNames v.callee.keccak)) (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16)
        (Impl.MlKem.X86_64.wiped1024 v.callee)) 32 := by
  have hside : calleeSide (Impl.MlKem.X86_64.encapsH1024W v.callee.lea v.suffix z.name z.code) (level v z).level 56 = true := by
    rcases wiped1024_cases v.callee with e | e
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.encapsH1024) (z_side v.lea z)) (Nat.zero_le _) stub_r916
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.encapsH1024) (z_side v.lea z)) (Nat.zero_le _) stub_r932
  refine entry_scrubbed (level v z) v.callee _ (fun c => Impl.MlKem.X86_64.encapsH1024W c v.suffix z.name z.code)
    (Proof.MlKem.X86_64.encapsH1024W_scrubbed v.lea z) hc (Proof.MlKem.X86_64.encapsH1024W_spSafe v.lea z) hside
    (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro vs m₁ m₂ hl hb h
    obtain ⟨a, b, c, d, e, f, rfl⟩ := Scrubbed.vs6 hl
    simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₁ at h
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    rw [← bytesAt_agree0 hb.1 (by decide) (n := 1568) (by decide),
      ← bytesAt_agree0 hb.2.1 (by decide) (n := 32) (by decide)]
    exact h
  · intro vs m₁ m₂ m' r hl _ hb h
    obtain ⟨a, b, c, d, e, f, rfl⟩ := Scrubbed.vs6 hl
    simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₁ m' r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₂ m' r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe6, Scrubbed.encapsH1024Post] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, wiped_pre hb.2.2.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.1 (by decide) (n := 1568) (by decide),
      ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
    exact h1
  · intro vs m m₁ m₂ r hl _ hb h
    obtain ⟨a, b, c, d, e, f, rfl⟩ := Scrubbed.vs6 hl
    simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m m₁ r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe6, Scrubbed.encapsH1024Post] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.2.1 (by decide) (n := 32) (by decide),
      ← bytesAt_agree0 hb.2.2.2.2.1 (by decide) (n := 1568) (by decide)]
    exact h1
  · exact ⟨encapsHSat 1568 1568 36352, by
      sig_pre [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact encapsHSat_h (ekLen := 1568) (ctLen := 1568) (scr := 36352) (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)⟩
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    obtain ⟨a, b, c, d, e, f, rfl⟩ := Scrubbed.vs6 hl
    simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    show Spec.MlKem.leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem1024 (bytesAt m₁ a 1568)) =
      Spec.MlKem.leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem1024 (bytesAt m₂ a 1568))
    rw [bytesAt_agree0 hb.1 (by decide) (n := 1568) (by decide)]

/-! ### `vg_mlkem1024_encaps` -/

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encaps1024S_wiped (v : Sample4Impl) (z : ZeroizeImpl)
    (hc : Slotted (slotsOf v.callee) 0 (Impl.MlKem.X86_64.encaps1024W v.callee.lea v.suffix z.name z.code)
      (Impl.MlKem.X86_64.encaps1024W v.callee.slots v.suffix z.name z.code)) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps1024E .slots (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encaps1024Contract (abi.withFns (spongeNames v.callee.keccak)) (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16)
        (Impl.MlKem.X86_64.wipedEnc1024 v.callee)) 32 := by
  have hside : calleeSide (Impl.MlKem.X86_64.encaps1024W v.callee.lea v.suffix z.name z.code) (level v z).level 56 = true := by
    rcases wipedEnc1024_cases v.callee with e | e
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.encaps1024) (z_side v.lea z)) (Nat.zero_le _) stub_r816
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.encaps1024) (z_side v.lea z)) (Nat.zero_le _) stub_r832
  refine entry_scrubbed (level v z) v.callee _ (fun c => Impl.MlKem.X86_64.encaps1024W c v.suffix z.name z.code)
    (Proof.MlKem.X86_64.encaps1024W_scrubbed v.lea z) hc (Proof.MlKem.X86_64.encaps1024W_spSafe v.lea z) hside
    (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro vs m₁ m₂ hl _ _
    obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
    trivial
  · intro vs m₁ m₂ m' r hl _ hb h
    obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
    simp only [Spec.MlKem1024.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m₁ m' r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m₂ m' r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe5, Scrubbed.encaps1024Post] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, wiped_pre hb.2.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.1 (by decide) (n := 1568) (by decide),
      ← bytesAt_agree0 hb.2.1 (by decide) (n := 32) (by decide)]
    exact h1
  · intro vs m m₁ m₂ r hl _ hb h
    obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
    simp only [Spec.MlKem1024.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m m₁ r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe5, Scrubbed.encaps1024Post] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide),
      ← bytesAt_agree0 hb.2.2.2.1 (by decide) (n := 1568) (by decide)]
    exact h1
  · exact ⟨encapsSat 1568 1568 36352, by
      sig_pre [Spec.MlKem1024.encapsSig, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)⟩
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
    simp only [Spec.MlKem1024.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    show Spec.MlKem.leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem1024 (bytesAt m₁ a 1568)) =
      Spec.MlKem.leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem1024 (bytesAt m₂ a 1568))
    rw [bytesAt_agree0 hb.1 (by decide) (n := 1568) (by decide)]

/-! ### `vg_mlkem768_keygen_matrix` -/

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub VG.Proof.MlKem.X86_64.MatrixScrub in
theorem keyGenMS_wiped (v : Sample4Impl) (z : ZeroizeImpl)
    (hc : Slotted (slotsOf v.callee) 0 (Impl.MlKem.X86_64.keyGenMW v.callee.lea v.suffix z.name z.code)
      (Impl.MlKem.X86_64.keyGenMW v.callee.slots v.suffix z.name z.code)) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGenME .slots (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrixWriteContract (abi.withFns (spongeNames v.callee.keccak)) (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16)
        (Impl.MlKem.X86_64.wipedKg768 v.callee) (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee))) 32 := by
  have hside : calleeSide (Impl.MlKem.X86_64.keyGenMW v.callee.lea v.suffix z.name z.code) (level v z).level 56 = true := by
    rcases wipedKg768_cases v.callee with e | e
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.keyGenM) (z_side v.lea z)) (Nat.zero_le _) stub_rcxj
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.keyGenM) (z_side v.lea z)) (Nat.zero_le _) stub_rcx
  refine entry_scrubbed (level v z) v.callee _ (fun c => Impl.MlKem.X86_64.keyGenMW c v.suffix z.name z.code)
    (keyGenMatrixWW v.lea z) hc (keyGenMW_spSafe v.lea z) hside (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro vs m₁ m₂ hl hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ at h
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    have e3 : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)
    rw [← e3]
    exact h
  · intro vs m₁ m₂ m' r hl _ hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.keyGenMatrixWritePost, Scrubbed.keyGenPost] at h ⊢
    obtain ⟨⟨h1, ht, hl'⟩, h2⟩ := h
    have e1 : bytesAt m₁ a 32 = bytesAt m₂ a 32 := bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide)
    have e2 : bytesAt m₁ (a + 32) 32 = bytesAt m₂ (a + 32) 32 :=
      bytesAt_agree hb.1 (by decide) (o := 32) (n := 32) (by decide)
    have e3 : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)
    refine ⟨⟨?_, ?_, fun hx => ?_⟩, wiped_pre hb.2.2.2 h2⟩
    · rw [← e1, ← e2]
      exact h1
    · rw [← e1, ← e3]
      exact ht
    · rw [← e1, ← e3]
      exact hl' hx
  · intro vs m m₁ m₂ r hl _ hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.keyGenMatrixWritePost, Scrubbed.keyGenPost] at h ⊢
    obtain ⟨⟨h1, ht, hl'⟩, h2⟩ := h
    have e : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)
    refine ⟨⟨?_, ?_, fun hx => ?_⟩, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    · rw [← bytesAt_agree0 hb.2.1 (by decide) (n := 1184) (by decide),
        ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 2400) (by decide)]
      exact h1
    · rw [← e]
      exact ht
    · rw [← e]
      exact hl' hx
  · exact ⟨keyGenMatrixSat 1184 7016 26624, by
      sig_pre [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
        Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    have e1 : bytesAt m₁ a 32 = bytesAt m₂ a 32 := bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide)
    have e3 : bytesAt m₁ (c + 2400) 4616 = bytesAt m₂ (c + 2400) 4616 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)
    show Spec.MlKem.leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt m₁ a 32)) ++
        Spec.MlKem.leakRho (bytesAt m₁ (c + 2400) 4616) =
      Spec.MlKem.leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt m₂ a 32)) ++
        Spec.MlKem.leakRho (bytesAt m₂ (c + 2400) 4616)
    rw [e1, e3]

/-! ### `vg_mlkem768_decaps_matrix` -/

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub VG.Proof.MlKem.X86_64.MatrixScrub in
theorem decapsMS_wiped (v : Sample4Impl) (z : ZeroizeImpl)
    (hc : Slotted (slotsOf v.callee) 0 (Impl.MlKem.X86_64.decapsMW v.callee.lea v.suffix z.name z.code)
      (Impl.MlKem.X86_64.decapsMW v.callee.slots v.suffix z.name z.code)) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decapsME .slots (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrixContract (abi.withFns (spongeNames v.callee.keccak)) (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16)
        (Impl.MlKem.X86_64.wipedEnc768 v.callee)) 32 := by
  have hside : calleeSide (Impl.MlKem.X86_64.decapsMW v.callee.lea v.suffix z.name z.code) (level v z).level 56 = true := by
    rcases wipedEnc768_cases v.callee with e | e
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.decapsM) (z_side v.lea z)) (Nat.zero_le _) stub_rcxz
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.decapsM) (z_side v.lea z)) (Nat.zero_le _) stub_rcx
  refine entry_scrubbed (level v z) v.callee _ (fun c => Impl.MlKem.X86_64.decapsMW c v.suffix z.name z.code)
    (decapsMatrixW v.lea z) hc (decapsMW_spSafe v.lea z) hside (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro vs m₁ m₂ hl hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ at h
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    have e1 : bytesAt m₁ a 2400 = bytesAt m₂ a 2400 := bytesAt_agree0 hb.1 (by decide) (n := 2400) (by decide)
    have e3 : bytesAt m₁ (a + 2400) 4616 = bytesAt m₂ (a + 2400) 4616 :=
      bytesAt_agree hb.1 (by decide) (o := 2400) (n := 4616) (by decide)
    rw [← e1, ← e3]
    exact h
  · intro vs m₁ m₂ m' r hl _ hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.decapsPost] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, wiped_pre hb.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.1 (by decide) (n := 2400) (by decide),
      ← bytesAt_agree0 hb.2.1 (by decide) (n := 1088) (by decide)]
    exact h1
  · intro vs m m₁ m₂ r hl _ hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.decapsPost] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
    exact h1
  · exact ⟨decapsMatrixSat 7016 1088 26624, by
      sig_pre [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    have e1 : bytesAt m₁ a 2400 = bytesAt m₂ a 2400 := bytesAt_agree0 hb.1 (by decide) (n := 2400) (by decide)
    have e3 : bytesAt m₁ (a + 2400) 4616 = bytesAt m₂ (a + 2400) 4616 :=
      bytesAt_agree hb.1 (by decide) (o := 2400) (n := 4616) (by decide)
    show Spec.MlKem.leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m₁ a 2400)) ++
        Spec.MlKem.leakRho (bytesAt m₁ (a + 2400) 4616) =
      Spec.MlKem.leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m₂ a 2400)) ++
        Spec.MlKem.leakRho (bytesAt m₂ (a + 2400) 4616)
    rw [e1, e3]

/-! ### `vg_mlkem1024_keygen_matrix` -/

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub VG.Proof.MlKem.X86_64.MatrixScrub in
theorem keyGen1024MS_wiped (v : Sample4Impl) (z : ZeroizeImpl)
    (hc : Slotted (slotsOf v.callee) 0 (Impl.MlKem.X86_64.keyGen1024MW v.callee.lea v.suffix z.name z.code)
      (Impl.MlKem.X86_64.keyGen1024MW v.callee.slots v.suffix z.name z.code)) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024ME .slots (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrix1024WriteContract (abi.withFns (spongeNames v.callee.keccak)) (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16)
        (Impl.MlKem.X86_64.wipedKg1024 v.callee) (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee))) 32 := by
  have hside : calleeSide (Impl.MlKem.X86_64.keyGen1024MW v.callee.lea v.suffix z.name z.code) (level v z).level 56 = true := by
    rcases wipedKg1024_cases v.callee with e | e
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.keyGen1024M) (z_side v.lea z)) (Nat.zero_le _) stub_rcxk
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.keyGen1024M) (z_side v.lea z)) (Nat.zero_le _) stub_rcx32
  refine entry_scrubbed (level v z) v.callee _ (fun c => Impl.MlKem.X86_64.keyGen1024MW c v.suffix z.name z.code)
    (keyGenMatrix1024W v.lea z) hc (keyGen1024MW_spSafe v.lea z) hside (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro vs m₁ m₂ hl hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ at h
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    have e3 : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)
    rw [← e3]
    exact h
  · intro vs m₁ m₂ m' r hl _ hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.keyGenMatrix1024WritePost, Scrubbed.keyGen1024Post] at h ⊢
    obtain ⟨⟨h1, ht, hl'⟩, h2⟩ := h
    have e1 : bytesAt m₁ a 32 = bytesAt m₂ a 32 := bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide)
    have e2 : bytesAt m₁ (a + 32) 32 = bytesAt m₂ (a + 32) 32 :=
      bytesAt_agree hb.1 (by decide) (o := 32) (n := 32) (by decide)
    have e3 : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)
    refine ⟨⟨?_, ?_, fun hx => ?_⟩, wiped_pre hb.2.2.2 h2⟩
    · rw [← e1, ← e2]
      exact h1
    · rw [← e1, ← e3]
      exact ht
    · rw [← e1, ← e3]
      exact hl' hx
  · intro vs m m₁ m₂ r hl _ hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.keyGenMatrix1024WritePost, Scrubbed.keyGen1024Post] at h ⊢
    obtain ⟨⟨h1, ht, hl'⟩, h2⟩ := h
    have e : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)
    refine ⟨⟨?_, ?_, fun hx => ?_⟩, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    · rw [← bytesAt_agree0 hb.2.1 (by decide) (n := 1568) (by decide),
        ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 3168) (by decide)]
      exact h1
    · rw [← e]
      exact ht
    · rw [← e]
      exact hl' hx
  · exact ⟨keyGenMatrixSat 1568 11368 36352, by
      sig_pre [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
        Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    have e1 : bytesAt m₁ a 32 = bytesAt m₂ a 32 := bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide)
    have e3 : bytesAt m₁ (c + 3168) 8200 = bytesAt m₂ (c + 3168) 8200 :=
      bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)
    show Spec.MlKem.leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt m₁ a 32)) ++
        Spec.MlKem.leakRho (bytesAt m₁ (c + 3168) 8200) =
      Spec.MlKem.leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt m₂ a 32)) ++
        Spec.MlKem.leakRho (bytesAt m₂ (c + 3168) 8200)
    rw [e1, e3]

/-! ### `vg_mlkem1024_decaps_matrix` -/

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub VG.Proof.MlKem.X86_64.MatrixScrub in
theorem decaps1024MS_wiped (v : Sample4Impl) (z : ZeroizeImpl)
    (hc : Slotted (slotsOf v.callee) 0 (Impl.MlKem.X86_64.decaps1024MW v.callee.lea v.suffix z.name z.code)
      (Impl.MlKem.X86_64.decaps1024MW v.callee.slots v.suffix z.name z.code)) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024ME .slots (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrix1024Contract (abi.withFns (spongeNames v.callee.keccak)) (56 + Impl.MlKem.X86_64.Fn.slotBytes + 8 + 16)
        (Impl.MlKem.X86_64.wipedDec1024 v.callee)) 32 := by
  have hside : calleeSide (Impl.MlKem.X86_64.decaps1024MW v.callee.lea v.suffix z.name z.code) (level v z).level 56 = true := by
    rcases wipedDec1024_cases v.callee with e | e
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.decaps1024M) (z_side v.lea z)) (Nat.zero_le _) stub_rcx16z
    · exact calleeSide_of_stubSide (callWipe_fillE _ e _ _ (body_side z v.lea.sides.decaps1024M) (z_side v.lea z)) (Nat.zero_le _) stub_rcx32
  refine entry_scrubbed (level v z) v.callee _ (fun c => Impl.MlKem.X86_64.decaps1024MW c v.suffix z.name z.code)
    (decapsMatrix1024W v.lea z) hc (decaps1024MW_spSafe v.lea z) hside (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro vs m₁ m₂ hl hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ at h
    change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr] _ _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    have e1 : bytesAt m₁ a 3168 = bytesAt m₂ a 3168 := bytesAt_agree0 hb.1 (by decide) (n := 3168) (by decide)
    have e3 : bytesAt m₁ (a + 3168) 8200 = bytesAt m₂ (a + 3168) 8200 :=
      bytesAt_agree hb.1 (by decide) (o := 3168) (n := 8200) (by decide)
    rw [← e1, ← e3]
    exact h
  · intro vs m₁ m₂ m' r hl _ hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.decaps1024Post] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, wiped_pre hb.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.1 (by decide) (n := 3168) (by decide),
      ← bytesAt_agree0 hb.2.1 (by decide) (n := 1568) (by decide)]
    exact h1
  · intro vs m m₁ m₂ r hl _ hb h
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ r at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.decaps1024Post] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
    exact h1
  · exact ⟨decapsMatrixSat 11368 1568 36352, by
      sig_pre [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
        Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
        Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
    simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    have e1 : bytesAt m₁ a 3168 = bytesAt m₂ a 3168 := bytesAt_agree0 hb.1 (by decide) (n := 3168) (by decide)
    have e3 : bytesAt m₁ (a + 3168) 8200 = bytesAt m₂ (a + 3168) 8200 :=
      bytesAt_agree hb.1 (by decide) (o := 3168) (n := 8200) (by decide)
    show Spec.MlKem.leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m₁ a 3168)) ++
        Spec.MlKem.leakRho (bytesAt m₁ (a + 3168) 8200) =
      Spec.MlKem.leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m₂ a 3168)) ++
        Spec.MlKem.leakRho (bytesAt m₂ (a + 3168) 8200)
    rw [e1, e3]

/-! ## Each function as emitted for its implementation's entry -/


open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem.encapsApi`'s function as emitted for `v.entry`, with what it wipes. -/
theorem encapsE_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsE v.entry (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsContract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack (Impl.MlKem.X86_64.wipedEnc768 v.callee)) 32 := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.KemScrub.encaps_wiped v z
  · exact encapsS_wiped v z (v.slotted h v.callee.keccak v.suffix z.name z.code).1

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem.encapsApi`'s function as emitted for `v.entry` meets its contract in
constant time and returns without secret residue. -/
theorem encapsE_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsE v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.encapsApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) 32 :=
  Scrubbed.encaps_spec (encapsE_wiped v z) id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encapsE_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.encapsOut.Of abi (Impl.MlKem.X86_64.Fn.encapsE v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.encapsApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) := by
  have := Scrubbed.encaps_public (encapsE_wiped v z)
  revert this
  cases v.entry <;> exact id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encapsE_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.encapsE v.entry (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.KemScrub.encaps_spSafe v z
  · exact goFramed_spSafe <| scrubKsCall_spSafe <| forwardAt_spSafe <|
      (v.slotted h v.callee.keccak v.suffix z.name z.code).1.all (fun _ => rfl) (Proof.MlKem.X86_64.encapsW_spSafe v.lea z)

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem.keyGenMatrixApi`'s function as emitted for `v.entry`, with what it wipes. -/
theorem keyGenME_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGenME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrixWriteContract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack (Impl.MlKem.X86_64.wipedKg768 v.callee) (KeyGenMat.kgFsel 3 (Impl.MlKem.X86_64.keyGenKeeps v.callee))) 32 := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.MatrixScrub.keyGenMatrix_wiped v z
  · exact keyGenMS_wiped v z (v.slotted h v.callee.keccak v.suffix z.name z.code).2.1

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem.keyGenMatrixApi`'s function as emitted for `v.entry` meets its contract in
constant time and returns without secret residue. -/
theorem keyGenME_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGenME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.keyGenMatrixApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) 32 :=
  Scrubbed.keyGenMatrixWrite_spec (keyGenME_wiped v z) id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem keyGenME_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.keyGenMatrixOut.Of abi (Impl.MlKem.X86_64.Fn.keyGenME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.keyGenMatrixApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) := by
  have := Scrubbed.keyGenMatrixWrite_public (keyGenME_wiped v z)
  revert this
  cases v.entry <;> exact id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem keyGenME_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.keyGenME v.entry (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.MatrixScrub.keyGenMatrix_spSafe v z
  · exact goFramed_spSafe <| scrubKsCall_spSafe <| forwardAt_spSafe <|
      (v.slotted h v.callee.keccak v.suffix z.name z.code).2.1.all (fun _ => rfl) (MatrixScrub.keyGenMW_spSafe v.lea z)

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem.decapsMatrixApi`'s function as emitted for `v.entry`, with what it wipes. -/
theorem decapsME_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decapsME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrixContract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack (Impl.MlKem.X86_64.wipedEnc768 v.callee)) 32 := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.MatrixScrub.decapsMatrix_wiped v z
  · exact decapsMS_wiped v z (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.1

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem.decapsMatrixApi`'s function as emitted for `v.entry` meets its contract in
constant time and returns without secret residue. -/
theorem decapsME_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decapsME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.decapsMatrixApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) 32 :=
  Scrubbed.decapsMatrix_spec (decapsME_wiped v z) id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem decapsME_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.decapsMatrixOut.Of abi (Impl.MlKem.X86_64.Fn.decapsME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.decapsMatrixApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) := by
  have := Scrubbed.decapsMatrix_public (decapsME_wiped v z)
  revert this
  cases v.entry <;> exact id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem decapsME_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.decapsME v.entry (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.MatrixScrub.decapsMatrix_spSafe v z
  · exact goFramed_spSafe <| scrubKsCall_spSafe <| forwardAt_spSafe <|
      (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.1.all (fun _ => rfl) (MatrixScrub.decapsMW_spSafe v.lea z)

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem1024.encapsHApi`'s function as emitted for `v.entry`, with what it wipes. -/
theorem encapsH1024E_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH1024E v.entry (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsH1024Contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack (Impl.MlKem.X86_64.wiped1024 v.callee)) 32 := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.KemScrub.encapsH1024_wiped v z
  · exact encapsH1024S_wiped v z (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.2.1

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem1024.encapsHApi`'s function as emitted for `v.entry` meets its contract in
constant time and returns without secret residue. -/
theorem encapsH1024E_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH1024E v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.encapsHApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) 32 :=
  Scrubbed.encapsH1024_spec (encapsH1024E_wiped v z) id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encapsH1024E_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.encapsHOut.Of abi (Impl.MlKem.X86_64.Fn.encapsH1024E v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.encapsHApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) := by
  have := Scrubbed.encapsH1024_public (encapsH1024E_wiped v z)
  revert this
  cases v.entry <;> exact id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encapsH1024E_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.encapsH1024E v.entry (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.KemScrub.encapsH1024_spSafe v z
  · exact goFramed_spSafe <| scrubKsCall_spSafe <| forwardAt_spSafe <|
      (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.2.1.all (fun _ => rfl) (Proof.MlKem.X86_64.encapsH1024W_spSafe v.lea z)

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem1024.encapsApi`'s function as emitted for `v.entry`, with what it wipes. -/
theorem encaps1024E_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps1024E v.entry (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encaps1024Contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack (Impl.MlKem.X86_64.wipedEnc1024 v.callee)) 32 := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.KemScrub.encaps1024_wiped v z
  · exact encaps1024S_wiped v z (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.2.2.1

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem1024.encapsApi`'s function as emitted for `v.entry` meets its contract in
constant time and returns without secret residue. -/
theorem encaps1024E_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps1024E v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.encapsApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) 32 :=
  Scrubbed.encaps1024_spec (encaps1024E_wiped v z) id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encaps1024E_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.encapsOut.Of abi (Impl.MlKem.X86_64.Fn.encaps1024E v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.encapsApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) := by
  have := Scrubbed.encaps1024_public (encaps1024E_wiped v z)
  revert this
  cases v.entry <;> exact id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem encaps1024E_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.encaps1024E v.entry (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.KemScrub.encaps1024_spSafe v z
  · exact goFramed_spSafe <| scrubKsCall_spSafe <| forwardAt_spSafe <|
      (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.2.2.1.all (fun _ => rfl) (Proof.MlKem.X86_64.encaps1024W_spSafe v.lea z)

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem1024.keyGenMatrixApi`'s function as emitted for `v.entry`, with what it wipes. -/
theorem keyGen1024ME_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024ME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrix1024WriteContract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack (Impl.MlKem.X86_64.wipedKg1024 v.callee) (KeyGenMat.kgFsel 4 (Impl.MlKem.X86_64.keyGen1024Keeps v.callee))) 32 := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.MatrixScrub.keyGenMatrix1024_wiped v z
  · exact keyGen1024MS_wiped v z (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.2.2.2.1

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem1024.keyGenMatrixApi`'s function as emitted for `v.entry` meets its contract in
constant time and returns without secret residue. -/
theorem keyGen1024ME_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024ME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.keyGenMatrixApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) 32 :=
  Scrubbed.keyGenMatrix1024Write_spec (keyGen1024ME_wiped v z) id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem keyGen1024ME_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.keyGenMatrixOut.Of abi (Impl.MlKem.X86_64.Fn.keyGen1024ME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.keyGenMatrixApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) := by
  have := Scrubbed.keyGenMatrix1024Write_public (keyGen1024ME_wiped v z)
  revert this
  cases v.entry <;> exact id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem keyGen1024ME_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.keyGen1024ME v.entry (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.MatrixScrub.keyGenMatrix1024_spSafe v z
  · exact goFramed_spSafe <| scrubKsCall_spSafe <| forwardAt_spSafe <|
      (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.2.2.2.1.all (fun _ => rfl) (MatrixScrub.keyGen1024MW_spSafe v.lea z)

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem1024.decapsMatrixApi`'s function as emitted for `v.entry`, with what it wipes. -/
theorem decaps1024ME_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024ME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrix1024Contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack (Impl.MlKem.X86_64.wipedDec1024 v.callee)) 32 := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.MatrixScrub.decapsMatrix1024_wiped v z
  · exact decaps1024MS_wiped v z (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.2.2.2.2

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
/-- `Spec.MlKem1024.decapsMatrixApi`'s function as emitted for `v.entry` meets its contract in
constant time and returns without secret residue. -/
theorem decaps1024ME_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024ME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.decapsMatrixApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) 32 :=
  Scrubbed.decapsMatrix1024_spec (decaps1024ME_wiped v z) id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem decaps1024ME_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.decapsMatrixOut.Of abi (Impl.MlKem.X86_64.Fn.decaps1024ME v.entry (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.decapsMatrixApi.contract (abi.withFns (v.entry.fns (spongeNames v.callee.keccak))) v.entry.stack) := by
  have := Scrubbed.decapsMatrix1024_public (decaps1024ME_wiped v z)
  revert this
  cases v.entry <;> exact id

open VG.Proof.Zeroize.X86_64 (ZeroizeImpl) in
open VG.Proof.MlKem.X86_64.KemScrub in
theorem decaps1024ME_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.decaps1024ME v.entry (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true := by
  cases h : v.entry
  · exact Proof.MlKem.X86_64.MatrixScrub.decapsMatrix1024_spSafe v z
  · exact goFramed_spSafe <| scrubKsCall_spSafe <| forwardAt_spSafe <|
      (v.slotted h v.callee.keccak v.suffix z.name z.code).2.2.2.2.2.2.all (fun _ => rfl) (MatrixScrub.decaps1024MW_spSafe v.lea z)

/-! ## Frame records -/

instance {e : Impl.MlKem.X86_64.Entry} {v : VecLevel} {c : Callee4} {sfx zname : String} {zcode : Prog isa} :
    InRecordCode (Impl.MlKem.X86_64.Fn.encapsE e v c sfx zname zcode) := ⟨by cases e <;> rfl⟩

instance {e : Impl.MlKem.X86_64.Entry} {v : VecLevel} {c : Callee4} {sfx zname : String} {zcode : Prog isa} :
    InRecordCode (Impl.MlKem.X86_64.Fn.keyGenME e v c sfx zname zcode) := ⟨by cases e <;> rfl⟩

instance {e : Impl.MlKem.X86_64.Entry} {v : VecLevel} {c : Callee4} {sfx zname : String} {zcode : Prog isa} :
    InRecordCode (Impl.MlKem.X86_64.Fn.decapsME e v c sfx zname zcode) := ⟨by cases e <;> rfl⟩

instance {e : Impl.MlKem.X86_64.Entry} {v : VecLevel} {c : Callee4} {sfx zname : String} {zcode : Prog isa} :
    InRecordCode (Impl.MlKem.X86_64.Fn.encapsH1024E e v c sfx zname zcode) := ⟨by cases e <;> rfl⟩

instance {e : Impl.MlKem.X86_64.Entry} {v : VecLevel} {c : Callee4} {sfx zname : String} {zcode : Prog isa} :
    InRecordCode (Impl.MlKem.X86_64.Fn.encaps1024E e v c sfx zname zcode) := ⟨by cases e <;> rfl⟩

instance {e : Impl.MlKem.X86_64.Entry} {v : VecLevel} {c : Callee4} {sfx zname : String} {zcode : Prog isa} :
    InRecordCode (Impl.MlKem.X86_64.Fn.keyGen1024ME e v c sfx zname zcode) := ⟨by cases e <;> rfl⟩

instance {e : Impl.MlKem.X86_64.Entry} {v : VecLevel} {c : Callee4} {sfx zname : String} {zcode : Prog isa} :
    InRecordCode (Impl.MlKem.X86_64.Fn.decaps1024ME e v c sfx zname zcode) := ⟨by cases e <;> rfl⟩

end VG.Proof.MlKem.X86_64.Shared
