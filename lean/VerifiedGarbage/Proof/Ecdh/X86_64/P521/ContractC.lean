module

public import VerifiedGarbage.Proof.Ecdh.X86_64.P521.Contract
public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ecdsa.X86_64.Tables
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out

-- separate module: the contract with the comb's table of constants, which only the AVX512_IFMA exchange needs

/-!
# ECDH over P-521 on x86-64 with the comb's table of constants

`ecdhX86_64WC` is `ecdhX86_64W` with the static table of the six-base comb's constants (`VG_P521_ECDH_IFMA`,
`Impl.Fe48.X86_64.P521C6.ecdhConsts`) readable and held: the contract of `vg_ecdh_p521_ifma`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P521

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P521C6 (constsName constsWords ecdhConsts)

theorem constsWords_length : constsWords.length = 92 := by decide +kernel

/-- The comb's table of constants at its static, held, not wrapping around, and apart from the regions `wr`. -/
def TblHeldC (s : State) (wr : List Region) : Prop :=
  (∀ i < constsWords.length, s.mem.readW (s.syms constsName + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0) ∧
  (s.syms constsName).toNat + 8 * constsWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms constsName, 8 * constsWords.length⟩ r

/-- `ecdhX86_64W` with the comb's table of constants: the contract of `vg_ecdh_p521_ifma`. -/
def ecdhX86_64WC : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 66⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let peer : Region := ⟨s.gpr .rdx, 133⟩
    let scratch : Region := ⟨s.gpr .rcx, 16384⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, peer, ⟨s.syms constsName, 8 * constsWords.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 66 ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 16384 ≤ 2 ^ 64 ∧ TblHeldC s [out, scratch, ret]
  post := ecdhX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.syms constsName = s₂.syms constsName

/-- The memory of the contract's witness: the table at `0x100000` (irreducible: unfolding it in a definitional
check would evaluate the table). -/
@[irreducible] def satMemC : Mem := constMem 0x100000 constsWords

theorem satMemC_held : ∀ i < constsWords.length,
    satMemC.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0 := by
  unfold satMemC
  exact constMem_held _ _ (by rw [constsWords_length]; omega_using [])

/-- A state satisfying the precondition. -/
def satStateC : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMemC
  rd := [⟨0x2000, 66⟩, ⟨0x3000, 133⟩, ⟨0x100000, 736⟩]
  wr := [⟨0x1000, 66⟩, ⟨0x8000, 16384⟩]
  syms _ := 0x100000

theorem ecdhConsts_eq : ecdhConsts = [("VG_P521_ECDH_IFMA", constsWords)] := rfl

theorem sat_specC :
    (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst (X86_64.abi.withConsts ecdhConsts) 0
      Spec.Ecdh.P521.wideScratchWords).pre satStateC := by
  have held : ∀ i < constsWords.length, satStateC.mem.readW (satStateC.syms "VG_P521_ECDH_IFMA" +
      BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0 := satMemC_held
  sig_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.wideScratchWords, X86_64.abi,
    X86_64.argRegs, ecdhConsts_eq, Abi.withConsts, VG.Proof.Ecdsa.X86_64.constRegions_single, constsWords_length,
    Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

theorem sat_specC24 :
    (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst (X86_64.abi.withConsts ecdhConsts) 24
      Spec.Ecdh.P521.wideScratchWords).pre satStateC := by
  have held : ∀ i < constsWords.length, satStateC.mem.readW (satStateC.syms "VG_P521_ECDH_IFMA" +
      BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0 := satMemC_held
  sig_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.wideScratchWords, X86_64.abi,
    X86_64.argRegs, ecdhConsts_eq, Abi.withConsts, VG.Proof.Ecdsa.X86_64.constRegions_single, constsWords_length,
    Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

theorem impliesC :
    ecdhX86_64WC.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst (X86_64.abi.withConsts ecdhConsts) 0
      Spec.Ecdh.P521.wideScratchWords) where
  pre s h := by
    sig_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.wideScratchWords, X86_64.abi,
      X86_64.argRegs, ecdhConsts_eq, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hfit, hdw, hdr, -, ht, hw, h1, h2, h3, h4, h5, r1, -, -, r4, f0, -, -, f3⟩ := h
    refine ⟨?_, hw, h3, h1, h2, h4, h5, r1, r4, f0, f3, hheld, hfit, fun r hr => ?_⟩
    · rw [← List.take_append_drop (s.rd.length - 1) s.rd, ht, hd]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hdw _ (by rw [hw]; simp)
      · exact hdw _ (by rw [hw]; simp)
      · exact hdr
  post := by
    intro s s' _ h
    sig_post [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.wideScratchWords, X86_64.abi,
      X86_64.argRegs, ecdhConsts_eq, Abi.withConsts, ecdhX86_64WC, ecdhX86_64, ex]
    simp only [ecdhX86_64WC, ecdhX86_64, ex, Spec.P521.curve] at h
    revert h
    generalize Spec.Ecdh.exchange _ _ _ = q
    rcases q with _ | z <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.wideScratchWords, X86_64.abi,
      X86_64.argRegs, ecdhConsts_eq, Abi.withConsts] at h
    obtain ⟨h0, hs, -, h1, h2, h3, h4⟩ := h
    exact ⟨h0, h1, h2, h3, h4, hs⟩
  sat := ⟨satStateC, sat_specC⟩

/-- `Sig.pre_stack0_16` for any number of bytes of stack. -/
theorem pre_stack0_SC {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {sig : Sig} {pre : Curry (sig.words (X86_64.abi.withConsts (c :: cs)).ptrBits) (Mem → Prop)}
    {post : sig.Post (X86_64.abi.withConsts (c :: cs)).ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words (X86_64.abi.withConsts (c :: cs)).ptrBits) (Mem → List Nat))} {S : Nat}
    {s : State} (h : (sig.contract (X86_64.abi.withConsts (c :: cs)) pre post wa S leak).pre s) :
    (sig.contract (X86_64.abi.withConsts (c :: cs)) pre post wa 0 leak).pre s := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · obtain ⟨⟨hw, hdrop, hheld, hct, hal⟩, hrd, hwr, hpw, hres, hb, hp⟩ := h
    have hsub : ∀ r ∈ (X86_64.abi.withConsts (c :: cs)).reserved 0 s,
        r ∈ (X86_64.abi.withConsts (c :: cs)).reserved S s := by
      intro r hr; simp only [X86_64.abi, Abi.withConsts, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact .inl hr
    refine ⟨⟨?_, hdrop, hheld, fun t ht => ⟨(hct t ht).1, (hct t ht).2.1, fun r hr => (hct t ht).2.2 r (hsub r hr)⟩, hal⟩,
      hrd, hwr, hpw, fun r hr => hres r (hsub r hr), hb, hp⟩
    exact X86_64.abi_wf0_S _ S s hw

/-- `Contract.Implies.stack16` for any number of bytes of stack. -/
theorem implies_stackSC {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {sig : Sig} {pre : Curry (sig.words (X86_64.abi.withConsts (c :: cs)).ptrBits) (Mem → Prop)}
    {post : sig.Post (X86_64.abi.withConsts (c :: cs)).ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words (X86_64.abi.withConsts (c :: cs)).ptrBits) (Mem → List Nat))} {S : Nat}
    {k₀ : Contract isa}
    (h : k₀.Implies (sig.contract (X86_64.abi.withConsts (c :: cs)) pre post wa 0 leak))
    (hsat : ∃ s, (sig.contract (X86_64.abi.withConsts (c :: cs)) pre post wa S leak).pre s) :
    k₀.Implies (sig.contract (X86_64.abi.withConsts (c :: cs)) pre post wa S leak) :=
  ⟨fun s hs => h.pre s (pre_stack0_SC hs), fun s s' hs hp => h.post s s' (pre_stack0_SC hs) hp,
    fun s₁ s₂ h₁ h₂ hp => h.pub s₁ s₂ (pre_stack0_SC h₁) (pre_stack0_SC h₂) hp, hsat⟩

/-- The contract with 24 bytes of stack, for the calls' return addresses (nested three deep). -/
theorem implies24C :
    ecdhX86_64WC.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst (X86_64.abi.withConsts ecdhConsts) 24
      Spec.Ecdh.P521.wideScratchWords) :=
  implies_stackSC impliesC ⟨satStateC, sat_specC24⟩

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch24C (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst (X86_64.abi.withConsts ecdhConsts) 24
      Spec.Ecdh.P521.wideScratchWords).pre s)
    (hp : ecdhX86_64WC.post s b) : ecdhX86_64WC.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies24C.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 2) hs) (p := s.gpr .rdi) (n := 66)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64WC, ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

end VG.Proof.Ecdh.X86_64.P521
