module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhWin
import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Win
import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Z
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOddG
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Contract
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Ecdsa.X86_64.Tables
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx

-- separate module: the comb's link to the exchange, whose kernel checks no change to the exchange's own proof should repeat

/-!
# P-384's run-time comb as an ECDH multiplication

`mulQC` is the multiplication of `vg_ecdh_p384_ifma`: the odd window method's scalar prep with the constant
`32^J - 1 + 2^384`, then the comb (`combWin_ok`), which reads the static table of constants
(`VG_P384_ECDH_IFMA`, `ConstsG`): `mulQC_ok` is `mulQJEG_with` for it.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384
open VG.Proof.Fe48.X86_64.P384EcdhWin (ConstsAt combV KW)
open VG.Impl.Fe48.X86_64.P384EcdhWin (constsName constsWords ecdhConsts)
open VG.Impl.Ecdh.X86_64 (combE)

/-- The static table of the comb's constants: readable, its words, and past the working space. -/
def ConstsG (base : Addr) (s : State) : Prop :=
  InRegions s.rd (s.syms constsName) (8 * constsWords.length) ∧
  (∀ i < constsWords.length, s.mem.readW (s.syms constsName + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0) ∧
  (s.syms constsName).toNat + 8 * constsWords.length ≤ 2 ^ 64 ∧
  Region.Disjoint ⟨s.syms constsName, 8 * constsWords.length⟩ ⟨base, 8192⟩

theorem ConstsG.at {base : Addr} {s : State} (h : ConstsG base s) : ConstsAt base (s.syms constsName) s := by
  obtain ⟨⟨r, hr, hc⟩, hv, hn, hf⟩ := h
  exact ⟨rfl, ⟨⟨r, List.mem_append_left _ hr, hc⟩, hv⟩, hn, hf⟩

/-- The table's bytes are past the working space. -/
theorem consts_out {base T : Addr} (hn : T.toNat + 8 * constsWords.length ≤ 2 ^ 64)
    (hf : Region.Disjoint ⟨T, 8 * constsWords.length⟩ ⟨base, 8192⟩) :
    ∀ i < constsWords.length, ∀ b < 8, 8192 ≤ Mont.ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  intro i hi b hb
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc := Offset.contains_base T (d := 8 * i + b) (n := 1) (k := 8 * constsWords.length) (by omega) (by omega)
  have := hf _ hc
  simp only [Region.Contains, Nat.not_le] at this
  simp only [Mont.ofs]
  omega

theorem ConstsG.keep {base : Addr} {s s' : State} (h : ConstsG base s) (hy : s'.syms = s.syms) (hrd : s'.rd = s.rd)
    (hb : Beyond base wide s.mem s'.mem) : ConstsG base s' := by
  obtain ⟨hr, hv, hn, hf⟩ := h
  refine ⟨by rw [hrd, hy]; exact hr, fun i hi => ?_, by rw [hy]; exact hn, by rw [hy]; exact hf⟩
  rw [hy, ← hv i hi]
  exact Mem.readW_congr fun b hb' => hb _ (consts_out hn hf i hi b (by omega_using [hb']))

/-- The multiplication with the comb of the plane's phase `pl` inlined at every depth. -/
def mulQCG (pl : Prog isa) : Prog isa := .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p384xi))
  (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO p384xi combE)
    (.seq (Impl.Fe48.X86_64.P384C6.combWinG pl KW).inlineAll (.block (Impl.Ecdh.X86_64.Cfg.fixSign p384xi))))

/-- The multiplication with the comb inlined at every depth. -/
def mulQC : Prog isa := mulQCG Impl.Fe48.X86_64.P384C6.plane

/-- The multiplication with the comb of 512-bit products in its doublings (`P384C6Z.planeZ`). -/
def mulQCZ : Prog isa := mulQCG Impl.Fe48.X86_64.P384C6Z.planeZ

theorem jwQO_eq : jwQO p384xi = KW := by kernel_rfl

private theorem mulQCG_ok {pl : Prog isa} (hpl : VG.Proof.Fe48.X86_64.P384C6.PlaneOk pl) (hc : CfgOk p384xi) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    MulOkG p384xi (mulQCG pl) (mulQJW p384xi ++ combV) [] ConstsG := by
  unfold mulQCG
  refine mulQJEG_with hc (Or.inr rfl) hL hK (by decide +kernel) (by decide +kernel) (fun h hy hrd hb => h.keep hy hrd hb)
    (by unfold FixedOk; decide) (by decide) fun {P} hP {k} _ {base} {s} hs hM hG {g} _ hF => ?_
  rw [Proof.Fe48.X86_64.P384.inline_inlineAll, jwQO_eq]
  rw [jwQO_eq] at hM hF
  have hw := VG.Proof.Fe48.X86_64.P384C6.combWin_okCG hpl (C := p384xi.C) rfl hL hO hc.am3 hs hG.at hM hF hP
  refine WP.mono hw fun s' ⟨a, b, c, d, e⟩ => ⟨a, b.mono fun w hw => List.mem_append_right _ hw, c, d, ?_⟩
  intro kO hk h1 h2
  have he : combE % 2 = 0 := by decide +kernel
  have hE1 : 0 < combE := by decide +kernel
  have hk' : k - combE = kO := by omega
  have := e ⟨by omega, by omega, by omega⟩
  rw [hk'] at this
  exact this

/-- The comb computes `[d]P` on P-384, reading the static table of its constants. -/
theorem mulQC_ok (hc : CfgOk p384xi) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    MulOkG p384xi mulQC (mulQJW p384xi ++ combV) [] ConstsG :=
  mulQCG_ok VG.Proof.Fe48.X86_64.P384C6.plane_ok hc hL hO hK

/-- `mulQC_ok` with 512-bit products in the plane's doublings. -/
theorem mulQCZ_ok (hc : CfgOk p384xi) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    MulOkG p384xi mulQCZ (mulQJW p384xi ++ combV) [] ConstsG :=
  mulQCG_ok VG.Proof.Fe48.X86_64.P384C6Z.plane_okZ hc hL hO hK

open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass in
/-- `mulQC_ok`'s comb before the power: `[k]P` in projective coordinates (`mulQJEG_proj`), for a caller other than
the exchange (verification). -/
private theorem mulQCPG_ok {pl : Prog isa} (hpl : VG.Proof.Fe48.X86_64.P384C6.PlaneOk pl) (hc : CfgOk p384xi) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve)
    {base : Addr} {s : State} (hs : Scr s base wide) (hG₀ : ConstsG base s) {g : Reg → BitVec 64}
    (F : Fixed p384xi base g s.mem) {P : Spec.Weierstrass.Point p384xi.C} (hP : Spec.Weierstrass.onCurve p384xi.C P = true)
    (hpx : sv p384xi base s PX < p384xi.C.p) (hpy : sv p384xi base s PY < p384xi.C.p)
    (hrep : Weierstrass.Rep p384xi.C (tmv p384xi.C p384xi.n base s (p384xi.sl PX))
      (tmv p384xi.C p384xi.n base s (p384xi.sl PY)) (tmv p384xi.C p384xi.n base s (p384xi.sl ONEP)) P)
    {k : Nat} (hk : sv p384xi base s K = k) (hk8 : k < 2 ^ (8 * p384xi.C.len))
    (ht₀ : s.mem (off base (bitsAt p384xi.n 0)) = if k.testBit 0 then 1 else 0) :
    WP isa (mulQCG pl).inline s (MulPostP p384xi (mulQJW p384xi ++ combV) base g P k s) := by
  unfold mulQCG
  refine mulQJEG_proj hc (Or.inr rfl) hL hK (by decide +kernel) (by decide +kernel) (fun h hy hrd hb => h.keep hy hrd hb)
    (by unfold FixedOk; decide) (by decide) (fun {P} hP {k} _ {base} {s} hs hM hG {g} _ hF => ?_) hs hG₀ F hP hpx hpy
    hrep hk hk8 ht₀
  rw [Proof.Fe48.X86_64.P384.inline_inlineAll, jwQO_eq]
  rw [jwQO_eq] at hM hF
  have hw := VG.Proof.Fe48.X86_64.P384C6.combWin_okCG hpl (C := p384xi.C) rfl hL hO hc.am3 hs hG.at hM hF hP
  refine WP.mono hw fun s' ⟨a, b, c, d, e⟩ => ⟨a, b.mono fun w hw => List.mem_append_right _ hw, c, d, ?_⟩
  intro kO hk h1 h2
  have he : combE % 2 = 0 := by decide +kernel
  have hE1 : 0 < combE := by decide +kernel
  have hk' : k - combE = kO := by omega
  have := e ⟨by omega, by omega, by omega⟩
  rw [hk'] at this
  exact this

open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass in
/-- `mulQC_ok`'s comb before the power: `[k]P` in projective coordinates (`mulQJEG_proj`), for a caller other than
the exchange (verification). -/
theorem mulQCP_ok (hc : CfgOk p384xi) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve)
    {base : Addr} {s : State} (hs : Scr s base wide) (hG₀ : ConstsG base s) {g : Reg → BitVec 64}
    (F : Fixed p384xi base g s.mem) {P : Spec.Weierstrass.Point p384xi.C} (hP : Spec.Weierstrass.onCurve p384xi.C P = true)
    (hpx : sv p384xi base s PX < p384xi.C.p) (hpy : sv p384xi base s PY < p384xi.C.p)
    (hrep : Weierstrass.Rep p384xi.C (tmv p384xi.C p384xi.n base s (p384xi.sl PX))
      (tmv p384xi.C p384xi.n base s (p384xi.sl PY)) (tmv p384xi.C p384xi.n base s (p384xi.sl ONEP)) P)
    {k : Nat} (hk : sv p384xi base s K = k) (hk8 : k < 2 ^ (8 * p384xi.C.len))
    (ht₀ : s.mem (off base (bitsAt p384xi.n 0)) = if k.testBit 0 then 1 else 0) :
    WP isa mulQC.inline s (MulPostP p384xi (mulQJW p384xi ++ combV) base g P k s) :=
  mulQCPG_ok VG.Proof.Fe48.X86_64.P384C6.plane_ok hc hL hO hK hs hG₀ F hP hpx hpy hrep hk hk8 ht₀

open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass in
/-- `mulQCP_ok` with 512-bit products in the plane's doublings. -/
theorem mulQCZP_ok (hc : CfgOk p384xi) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve)
    {base : Addr} {s : State} (hs : Scr s base wide) (hG₀ : ConstsG base s) {g : Reg → BitVec 64}
    (F : Fixed p384xi base g s.mem) {P : Spec.Weierstrass.Point p384xi.C} (hP : Spec.Weierstrass.onCurve p384xi.C P = true)
    (hpx : sv p384xi base s PX < p384xi.C.p) (hpy : sv p384xi base s PY < p384xi.C.p)
    (hrep : Weierstrass.Rep p384xi.C (tmv p384xi.C p384xi.n base s (p384xi.sl PX))
      (tmv p384xi.C p384xi.n base s (p384xi.sl PY)) (tmv p384xi.C p384xi.n base s (p384xi.sl ONEP)) P)
    {k : Nat} (hk : sv p384xi base s K = k) (hk8 : k < 2 ^ (8 * p384xi.C.len))
    (ht₀ : s.mem (off base (bitsAt p384xi.n 0)) = if k.testBit 0 then 1 else 0) :
    WP isa mulQCZ.inline s (MulPostP p384xi (mulQJW p384xi ++ combV) base g P k s) :=
  mulQCPG_ok VG.Proof.Fe48.X86_64.P384C6Z.plane_okZ hc hL hO hK hs hG₀ F hP hpx hpy hrep hk hk8 ht₀

/-! ## The contract with the table of constants -/

theorem constsWords_length : constsWords.length = 296 := by decide +kernel

/-- The comb's table of constants at its static, held, not wrapping around, and apart from the regions `wr`. -/
def TblHeldC (s : State) (wr : List Region) : Prop :=
  (∀ i < constsWords.length, s.mem.readW (s.syms constsName + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0) ∧
  (s.syms constsName).toNat + 8 * constsWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms constsName, 8 * constsWords.length⟩ r

/-- `ecdhX86_64` with the comb's table of constants: the contract of `vg_ecdh_p384_ifma`. -/
def ecdhX86_64C : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 48⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let peer : Region := ⟨s.gpr .rdx, 97⟩
    let scratch : Region := ⟨s.gpr .rcx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, peer, ⟨s.syms constsName, 8 * constsWords.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 48 ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeldC s [out, scratch, ret]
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
  rd := [⟨0x2000, 48⟩, ⟨0x3000, 97⟩, ⟨0x100000, 2368⟩]
  wr := [⟨0x1000, 48⟩, ⟨0x8000, 8192⟩]
  syms _ := 0x100000

theorem ecdhConsts_eq : ecdhConsts = [("VG_P384_ECDH_IFMA", constsWords)] := rfl

theorem sat_specC :
    (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst (X86_64.abi.withConsts ecdhConsts)).pre
      satStateC := by
  have held := constsWords_length ▸ satMemC_held
  sig_pre [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, ecdhConsts_eq, Abi.withConsts, VG.Proof.Ecdsa.X86_64.constRegions_single, constsWords_length, Abi.constsHeld,
    stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | (with_reducible exact held) | rfl | decide

theorem sat_specC40 :
    (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst (X86_64.abi.withConsts ecdhConsts) 40).pre
      satStateC := by
  have held := constsWords_length ▸ satMemC_held
  sig_pre [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, ecdhConsts_eq, Abi.withConsts, VG.Proof.Ecdsa.X86_64.constRegions_single, constsWords_length, Abi.constsHeld,
    stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | (with_reducible exact held) | rfl | decide

theorem impliesC :
    ecdhX86_64C.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst (X86_64.abi.withConsts ecdhConsts)) where
  pre s h := by
    sig_pre [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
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
    sig_post [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, ecdhConsts_eq, Abi.withConsts, ecdhX86_64C, ecdhX86_64, ex]
    simp only [ecdhX86_64C, ecdhX86_64, ex, Spec.P384.curve] at h
    revert h
    generalize Spec.Ecdh.exchange _ _ _ = q
    rcases q with _ | z <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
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

/-- The contract with 40 bytes of stack, for the calls' return addresses (nested five deep). -/
theorem implies40C :
    ecdhX86_64C.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst (X86_64.abi.withConsts ecdhConsts) 40) :=
  implies_stackSC impliesC ⟨satStateC, sat_specC40⟩

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch40C (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst (X86_64.abi.withConsts ecdhConsts) 40).pre s)
    (hp : ecdhX86_64C.post s b) : ecdhX86_64C.post s (b.patch (holeN (s.gpr .rsp) 5) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies40C.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 4) hs) (p := s.gpr .rdi) (n := 48)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64C, ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

/-! ## The exchange -/

/-- What the comb writes keeps the constants, `d` and the flag (`MulW`). -/
theorem mulQC_w (hc : CfgOk p384xi) : MulW p384xi (mulQJW p384xi ++ combV) where
  fixed := (mulQJ_w hc).fixed.append (by unfold FixedOk; decide)
  d := apart_append (mulQJ_w hc).d (by decide)
  flag := apart_append (mulQJ_w hc).flag (by decide)

theorem pre_of_xC {s : State} (h : ecdhX86_64C.pre s) :
    EPreR p384xi [] [⟨s.syms constsName, 8 * constsWords.length⟩] s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11, -⟩ := h
  exact ⟨by rw [h1]; rfl, by rw [h2]; rfl, h3, h6, h7, h10, h11, by simp⟩

theorem consts_start {s : State} (h : ecdhX86_64C.pre s) : ConstsG (s.gpr .rcx) s := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, hv, hn, hd⟩ := h
  exact ⟨⟨_, by rw [h1]; simp, Region.contains_self _ _⟩, hv, hn, hd _ (by simp)⟩

/-- `exchangeWithKG_ok` with the check of the exchange's code that keeps `out` (`exchangeParkM`). -/
theorem exchangeWithVG_ok {c : Cfg} (hc : BaseCfgOk c) (hC : Weierstrass.Law c.C) {mq : Prog isa}
    {W : List (Nat × Nat)} {Z : List Nat} {G : Addr → State → Prop} {X : List Region}
    (hmq : MulOkG c mq W Z G) (hW : MulW c W) {s₀ : State} (hp : EPreR c Z X s₀)
    (hG : ∀ s : State, s.syms = s₀.syms → s.rd = s₀.rd → Beyond (s₀.gpr .rcx) wide s₀.mem s.mem → G (s₀.gpr .rcx) s)
    (flat : Bool)
    (hk : exchangeParkM (Impl.Ecdh.X86_64.Cfg.exchangeWith c mq flat).inline = true)
    (hx : exchangeTailK (Impl.Ecdh.X86_64.Cfg.exchangeWith c mq flat).inline = true)
    (hci : CheckInl c flat) :
    WP isa (Impl.Ecdh.X86_64.Cfg.exchangeWith c mq flat).inline s₀ fun s' =>
      (∀ r ∈ (Cfg.saved).map Prod.fst, s'.gpr r = s₀.gpr r) ∧ EPost c s₀ s' := by
  have h := hk
  rw [exchangeWith_inline] at h
  exact exchangeWithKG_ok hc hC hmq hW hp hG flat (KeepsLow.of_park (by decide) h) hx hci

/-- The exchange with the comb computes the specification's shared secret and restores the callee-saved
registers, given the checks of its code that the registration evaluates on its literal. -/
theorem exchangeC_ok (hc : CfgOk p384xi) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) {s₀ : State}
    (hp : ecdhX86_64C.pre s₀)
    (hk : exchangeParkM (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mulQC true).inline = true)
    (hx : exchangeTailK (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mulQC true).inline = true) :
    WP isa (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mulQC true).inline s₀ fun s' =>
      (∀ r ∈ (Cfg.saved).map Prod.fst, s'.gpr r = s₀.gpr r) ∧ EPost p384xi s₀ s' := by
  exact exchangeWithVG_ok hc hL (mulQC_ok hc hL hO hK) (mulQC_w hc) (pre_of_xC hp)
    (fun _ hy hrd hb => (consts_start hp).keep hy hrd hb) true hk hx (by decide)

/-- `exchangeC_ok` with 512-bit products in the plane's doublings. -/
theorem exchangeCZ_ok (hc : CfgOk p384xi) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) {s₀ : State}
    (hp : ecdhX86_64C.pre s₀)
    (hk : exchangeParkM (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mulQCZ true).inline = true)
    (hx : exchangeTailK (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mulQCZ true).inline = true) :
    WP isa (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mulQCZ true).inline s₀ fun s' =>
      (∀ r ∈ (Cfg.saved).map Prod.fst, s'.gpr r = s₀.gpr r) ∧ EPost p384xi s₀ s' := by
  exact exchangeWithVG_ok hc hL (mulQCZ_ok hc hL hO hK) (mulQC_w hc) (pre_of_xC hp)
    (fun _ hy hrd hb => (consts_start hp).keep hy hrd hb) true hk hx (by decide)

end VG.Proof.Ecdh.X86_64.P384
