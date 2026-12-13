module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.X86_64.TaintBound
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintBound
public meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Lit
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulBaseH
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.MulBaseP
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.P384.Curve
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitErase
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.P384.Order
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitErase
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.Ecdsa.P384
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Contract
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Sig
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.P384.Comb7Shape
public import VerifiedGarbage.Proof.P384.HComb64
import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.TCB.Sig
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.P384.Comb7Shape
meta import VerifiedGarbage.Proof.P384.HComb64
meta import VerifiedGarbage.Proof.Framework.Omega

/-! ### `Ecdsa.X86_64.P384.Tables`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-384 on x86-64: the comb's tables in a static

What the contracts of the functions that run the comb say of its tables
(`TblHeld`): held at the address of the static `VG_P384_COMB`, not wrapping
around, and apart from the writable regions and the return address; their
length (`p384W_length`, from the tables' shape alone); and a memory holding
them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64
open VG.Impl.Ecdsa.X86_64 (p384 CombData)

/-- P-384's comb. -/
abbrev p384d : CombData := ⟨7, Impl.P384.p384Comb7, Impl.P384.p384Comb7Start, "VG_P384_COMB", true, true⟩

/-- The words of P-384's tables. -/
abbrev p384W : List (BitVec 64) := p384.combWords p384d

theorem p384_combConsts : p384.combConsts = [("VG_P384_COMB", p384W)] := rfl

/-- The comb's tables at the static `VG_P384_COMB`, held, not wrapping around,
and apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < p384W.length, s.mem.readW (s.syms "VG_P384_COMB" + BitVec.ofNat 64 (8 * i)) 64 = p384W.getD i 0) ∧
  (s.syms "VG_P384_COMB").toNat + 8 * p384W.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_COMB", 8 * p384W.length⟩ r

theorem p384_tbl_len : Impl.P384.p384Comb7.length = 55 :=
  Proof.P384.p384Comb7_length

theorem p384_tbl_lenH : ∀ j < 55, (Impl.P384.p384Comb7.getD j []).length = 64 :=
  Proof.P384.p384Comb7_rows

/-- `p384W` has `55 · 64 · 12` words. -/
theorem p384W_length : p384W.length = 42240 :=
  (Proof.Weierstrass.tcombWords_length (n := p384.n) (R := p384.R) (p := p384.C.p)
    (H := 64) (tbl := Impl.P384.p384Comb7) p384_tbl_len p384_tbl_lenH).trans rfl

theorem constRegions_single (f : String → BitVec 64) (n : String) (w : List (BitVec 64)) :
    Abi.constRegions f [(n, w)] = [⟨f n, 8 * w.length⟩] := rfl

/-- The tables' region, `8 · 42240` bytes at the static's address. The proofs
rewrite with this rather than unfold `Abi.constRegions`: the kernel evaluates
closed arithmetic such as `8 * p384W.length` when it compares two forms of
it, which would build the tables' 42240 words. -/
theorem p384_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P384_COMB", p384W)] = [⟨f "VG_P384_COMB", 337920⟩] := by
  rw [constRegions_single, p384W_length]

/-- The memory of the contracts' witnesses: the tables at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem 0x100000 p384W

theorem satMem_held : ∀ i < p384W.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384W.getD i 0 := by
  unfold satMem
  exact constMem_held _ _ (by rw [p384W_length]; omega_using [])

/-! The signed comb's table (`p384s`, `Impl.P384.hcomb64`), as the comb's. -/

open VG.Impl.Ecdsa.X86_64 (p384s p384h4)

/-- The words of the signed comb's table. -/
abbrev p384sW : List (BitVec 64) := p384s.combWords p384h4.d

theorem p384s_combConsts : p384s.combConsts = [("VG_P384_HCOMB64", p384sW)] := rfl

/-- The signed comb's table at the static `VG_P384_HCOMB64`, held, not
wrapping around, and apart from the regions `wr`. -/
def TblHeldS (s : State) (wr : List Region) : Prop :=
  (∀ i < p384sW.length, s.mem.readW (s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i)) 64 = p384sW.getD i 0) ∧
  (s.syms "VG_P384_HCOMB64").toNat + 8 * p384sW.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_HCOMB64", 8 * p384sW.length⟩ r

/-- `p384sW` has `32 · 32 · 12` words. -/
theorem p384sW_length : p384sW.length = 6144 :=
  (Proof.Weierstrass.tcombWords_length (n := p384s.n) (R := p384s.R) (p := p384s.C.p) (H := 32)
    (tbl := Impl.P384.hcomb64) (Proof.Weierstrass.hamb_shape_of_check Proof.P384.hcomb64Checks).1
    (Proof.Weierstrass.hamb_shape_of_check Proof.P384.hcomb64Checks).2).trans rfl

/-- The table's region, `8 · 6144` bytes at the static's address. -/
theorem p384s_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P384_HCOMB64", p384sW)] = [⟨f "VG_P384_HCOMB64", 49152⟩] := by
  rw [constRegions_single, p384sW_length]

/-- The memory of the contracts' witnesses: the table at `0x100000`. -/
@[irreducible] def satMemS : Mem := constMem 0x100000 p384sW

theorem satMemS_held : ∀ i < p384sW.length,
    satMemS.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384sW.getD i 0 := by
  unfold satMemS
  exact constMem_held _ _ (by rw [p384sW_length]; omega_using [])

end VG.Proof.Ecdsa.X86_64.P384

end

end

/-! ### `Ecdsa.X86_64.P384.Contract`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-384 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.P384.inst` for x86-64, under the
calling convention with the comb's tables (`Abi.withConsts p384.combConsts`),
by name: `vg_ecdsa_p384_sign(out = rdi, d = rsi, digest = rdx, k = rcx,
scratch = r8)`, the result in `eax`, and the tables at the address of the
static `VG_P384_COMB`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.X86_64 (p384)

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.P384.curve (ofBytes (bytesAt m d 48)) (hashToInt Spec.P384.curve (bytesAt m digest 48))
    (ofBytes (bytesAt m k 48))

def signX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 96⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let digest : Region := ⟨s.gpr .rdx, 48⟩
    let k : Region := ⟨s.gpr .rcx, 48⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P384_COMB", 8 * p384W.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 96 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld s [out, scratch, ret]
  post s s' :=
    match sig s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 96 = encode Spec.P384.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 96 = List.replicate 96 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.syms "VG_P384_COMB" = s₂.syms "VG_P384_COMB"

/-- `signX86_64` with the signed comb's table at the static
`VG_P384_HCOMB64`: the contract of `vg_ecdsa_p384_sign` (`p384s`). -/
def signX86_64S : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 96⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let digest : Region := ⟨s.gpr .rdx, 48⟩
    let k : Region := ⟨s.gpr .rcx, 48⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P384_HCOMB64", 8 * p384sW.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 96 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeldS s [out, scratch, ret]
  post := signX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.syms "VG_P384_HCOMB64" = s₂.syms "VG_P384_HCOMB64"

end VG.Proof.Ecdsa.X86_64.P384

end

end

/-!
# ECDSA over P-384 on x86-64: `Verified`

P-384 is a curve the proof supports (`p384_ok`; `p384s_ok` for
`vg_ecdsa_p384_sign`, whose `[k]G` is by the signed comb of
`Impl.P384.hcomb64`, `p384s_hfacts`), given `Law` for its group law,
`PrimeOrder` and `InvSounds` for its inversions, which the registration file
supplies, so `sign_ok` gives the contract (`signX86_64S`)'s
postcondition; the callee-saved registers are restored, `rsp` is never
written, and every store is to `out` or `scratch`, which the return address
is apart from (`abiPreserved`). Constant time by taint tracking with the
address of the comb's static public (`taintSym`): the only branches are on
loop counters, and every address is an argument or the static's address
plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p384_nBits : 64 * p384.n ≤ Spec.Ecdsa.nBits p384.C := by
  show 384 ≤ Spec.P384.curve.n.log2 + 1
  have : 383 ≤ Spec.P384.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  omega_using [this]

/-- No bit of a hash of `48` bytes is dropped. -/
theorem p384_sh : p384.sh = 0 := by
  have h : 64 * 6 ≤ Spec.Ecdsa.nBits p384.C := p384_nBits
  show 8 * 48 - Spec.Ecdsa.nBits p384.C = 0; omega_using [h]

theorem p384_ok (hI : InvSounds) : CfgOk p384 where
  n0 := by decide
  n10 := by decide
  onG := Proof.P384.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask h := absurd h (by decide)
  sh := by rw [p384_sh]; decide
  comb d h := by cases h; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide⟩
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.P384.curve.p
    rw [show Spec.P384.curve.p =
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
      by decide +kernel]
    exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384.C.n_ne_zero Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

theorem p384_tbls (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start) :
    CombTbls p384 := by
  refine ⟨fun d h => ?_, fun _ h => by cases h⟩
  cases h
  have hb := Proof.P384.booth (J := 55) (k := p384.n) hL rfl rfl
  rw [show 64 * p384.n = p384.combBits from rfl] at hb
  exact ⟨hT, fun _ => hb⟩

theorem pre_of {s : State} (h : signX86_64.pre s) : Pre p384 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p384_combConsts, show p384.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, p384_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- `[k]G` is a call of `vg_p384_mul_base`, which calls the products
of its last addition. -/
theorem p384_mulBase : MulBaseOkI p384 :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! ## The signature: `p384s`, `[k]G` by the signed comb -/

theorem p384s_ok (hI : InvSounds) : CfgOk p384s where
  n0 := by decide
  n10 := by decide
  onG := Proof.P384.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask h := absurd h (by decide)
  sh := by rw [show p384s.sh = p384.sh from rfl, p384_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.P384.curve.p
    rw [show Spec.P384.curve.p =
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
      by decide +kernel]
    exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384s.C.n_ne_zero Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ h => by cases h
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

/-- `|d| ≤ 1365` for the signed comb's first digit. -/
theorem p384s_c0 : p384s.hcombC0 p384h4.d p384h4.s = 694062309031186191973521007654973366310363626097168182086 := by
  decide +kernel

theorem p384s_nc : p384s.hcombNc p384h4.d p384h4.s = 16 := by decide +kernel

/-- The signed comb's last addition is of distinct points for every `k < n`
(`HCombJFacts.safe`): its first digit `d` is never `k mod n`
(`Proof.P384.hcomb64Safe`). -/
theorem p384h_safe : ∀ k < p384s.C.n, (∀ f ∈ p384h4.fix, f.1 ≠ k) →
    ¬ (p384s.C.n : Int) ∣ ((k : Int) - hDig (k + p384s.hcombC0 p384h4.d p384h4.s) p384h4.d.w p384h4.s 0 0) := by
  intro k hk _
  rw [p384s_c0]
  exact Proof.P384.hcomb64Safe k hk

/-- What the proof of `vg_p384_mul_base` needs of the signed comb. -/
theorem p384s_hfacts (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) :
    HCombJFacts p384s p384h4 (ptN Spec.P384.curve Proof.P384.hcombP) where
  hamb := by rw [p384s_nc]; exact Proof.P384.hcomb64Ok hL
  gtab := rfl
  s2 := by decide
  sa := by decide
  w := by decide
  nc := by rw [p384s_nc]; decide
  N := by decide +kernel
  N8 := by unfold Cfg.hcombN; rw [p384s_nc]; decide
  nlt := by decide +kernel
  am3 := fun _ => by unfold AM3; decide +kernel
  ord := hO
  fix _ hf := by cases hf
  hsafe := hsafe_of_bound (by decide +kernel) (by decide) (by decide) (by rw [p384s_nc]; decide) (by decide +kernel)
    (by decide +kernel) p384h_safe

theorem p384s_tbls (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) : CombTbls p384s := by
  refine ⟨fun _ h => (by cases h), fun _ h => ?_⟩
  cases h
  exact ⟨_, p384s_hfacts hL hO⟩

theorem preS_of {s : State} (h : signX86_64S.pre s) : Pre p384s s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p384s_combConsts, show p384s.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, p384s_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- `[k]G` is a call of `vg_p384_mul_base`, by the signed comb, which calls
the products of its additions. -/
theorem p384s_mulBase : MulBaseOkI p384s :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! ## The baseline's signature: `p384b`, `[k]G` by the comb of products in pairs -/

open VG.Impl.Ecdsa.X86_64 (p384b p384hP)

theorem p384b_ok (hI : InvSounds) : CfgOk p384b where
  n0 := by decide
  n10 := by decide
  onG := Proof.P384.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask h := absurd h (by decide)
  sh := by rw [show p384b.sh = p384.sh from rfl, p384_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.P384.curve.p
    rw [Proof.P384.curve_p]
    exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384b.C.n_ne_zero Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ h => by cases h
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

theorem p384b_c0 : p384b.hcombC0 p384hP.d p384hP.s = 694062309031186191973521007654973366310363626097168182086 := by
  decide +kernel

theorem p384b_nc : p384b.hcombNc p384hP.d p384hP.s = 16 := by decide +kernel

theorem p384bh_safe : ∀ k < p384b.C.n, (∀ f ∈ p384hP.fix, f.1 ≠ k) →
    ¬ (p384b.C.n : Int) ∣ ((k : Int) - hDig (k + p384b.hcombC0 p384hP.d p384hP.s) p384hP.d.w p384hP.s 0 0) := by
  intro k hk _
  rw [p384b_c0]
  exact Proof.P384.hcomb64Safe k hk

/-- What the proof of `vg_p384_mul_base` needs of the signed comb, as for `p384s`. -/
theorem p384b_hfacts (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) :
    HCombJFacts p384b p384hP (ptN Spec.P384.curve Proof.P384.hcombP) where
  hamb := by rw [p384b_nc]; exact Proof.P384.hcomb64Ok hL
  gtab := rfl
  s2 := by decide
  sa := by decide
  w := by decide
  nc := by rw [p384b_nc]; decide
  N := by decide +kernel
  N8 := by unfold Cfg.hcombN; rw [p384b_nc]; decide
  nlt := by decide +kernel
  am3 := fun _ => by unfold AM3; decide +kernel
  ord := hO
  fix _ hf := by cases hf
  hsafe := hsafe_of_bound (by decide +kernel) (by decide) (by decide) (by rw [p384b_nc]; decide) (by decide +kernel)
    (by decide +kernel) p384bh_safe

theorem p384b_tbls (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) : CombTbls p384b := by
  refine ⟨fun _ h => (by cases h), fun _ h => ?_⟩
  cases h
  exact ⟨_, p384b_hfacts hL hO⟩

/-- `[k]G` is a call of `vg_p384_mul_base`, by the comb of products in pairs (`mulBodyOk_p384b`), which calls
the pairs of products and the products of its end. -/
theorem p384b_mulBase (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hI : InvSounds) :
    MulBaseOkI p384b :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun _ d hd => by
    cases hd
    exact mulBodyOk_p384b (p384b_ok hI).toBaseCfgOk hL (p384b_hfacts hL hO) p384b_nc⟩

/-- The table by columns, `VG_P384_HCOMB4T`. -/
abbrev p384bTW : List (BitVec 64) := tcombWordsCols 6 Impl.P384.hcomb64

/-- The signed comb's table, `VG_P384_HCOMB64`, as `p384b` computes it. -/
abbrev p384bW : List (BitVec 64) := p384b.combWords p384h4.d

theorem p384b_combConsts : p384b.combConsts = [("VG_P384_HCOMB64", p384bW), ("VG_P384_HCOMB4T", p384bTW)] := rfl

/-- `p384bTW` has `16 · 12 · 32` words. -/
theorem p384bTW_length : p384bTW.length = 6144 := by
  have hs := Proof.Weierstrass.hamb_shape_of_check Proof.P384.hcomb64Checks
  unfold p384bTW tcombWordsCols
  rw [Proof.Weierstrass.length_flatMap_uniform _ (2 * 6 * 32) _ (fun t ht => by
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht
    have := hs.2 j' (by rw [← hs.1]; exact hj')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at this
    simp only [Option.getD_some] at this
    rw [Proof.Weierstrass.length_flatMap_uniform _ 32 _ fun _ _ => by rw [List.length_map]; exact this,
      List.length_range]), hs.1]

/-- The memory of the contracts' witnesses: the signed comb's table at `0x100000`, the table by columns at
`0x200000` (irreducible: unfolding it in a definitional check would evaluate the tables). -/
@[irreducible] def satMemB : Mem := constMem2 0x100000 p384sW 0x200000 p384bTW

theorem satMemB_held : ∀ i < p384sW.length,
    satMemB.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384sW.getD i 0 := by
  unfold satMemB
  exact constMem2_held₁ _ _ _ _ (by rw [p384sW_length]; decide) (by rw [p384bTW_length]; decide)

theorem satMemB_heldT : ∀ i < p384bTW.length,
    satMemB.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = p384bTW.getD i 0 := by
  unfold satMemB
  exact constMem2_held₂ _ _ _ _ (by rw [p384bTW_length]; decide)

/-- `signX86_64` with the baseline's tables (`p384b.combConsts`, the signed comb's and the table by columns):
the contract of `vg_ecdsa_p384_sign` (`p384b`). -/
def signX86_64B : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 96⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let digest : Region := ⟨s.gpr .rdx, 48⟩
    let k : Region := ⟨s.gpr .rcx, 48⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k] ++ Abi.constRegions (fun n => s.syms n) p384b.combConsts ∧
      s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 96 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧
      TblsHeld p384b s [out, scratch, ret]
  post := signX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    ∀ c ∈ p384b.combConsts, s₁.syms c.1 = s₂.syms c.1

theorem preB_of {s : State} (h : signX86_64B.pre s) : Pre p384b s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, held, fun r hr => ⟨(fit r hr).1, fun w hw => ?_⟩⟩
  rw [h2] at hw
  exact (fit r hr).2 w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h <;> simp [h])

/-- `InlineOkN`, calls nested two deep (`vg_p384_mul_base` calls the
products), checked once for every theorem that needs it. -/
theorem sign_inlineOk : signP384.InlineOkN 2 = true := by lit_decide

/-- The signature inlined at every depth is the code the proofs run. -/
theorem sign_inlineAll : signP384.inlineAll = signI p384b := by kernel_rfl

theorem sign_x86 (hL : Law Spec.P384.curve)
    (hO : PrimeOrder Spec.P384.curve) (hI : InvSounds) (s : State)
    (hs : signX86_64B.pre s) :
    ∃ t s', Exec isa signP384.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64B.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okI (c := p384b) (p384b_ok hI).toBaseCfgOk hL
    (p384b_tbls hL hO) (preB_of hs) (p384b_mulBase hL hO hI)
  rw [← sign_inlineAll] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk
  have hmx : signP384.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (by lit_decide)
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact hro
      · exact hrs) (by decide)

/-- The base taint of the woven check: the arguments public, `out` and `scratch` the writable regions at `rdi`
and `r8`. -/
def signTB : VG.X86_64.Taint.T :=
  { regs := .ofList [.rdi, .rsi, .rdx, .rcx, .r8, .rsp], flags := false, lens := [96, 8192],
    bases := [(.rdi, 0, 0), (.r8, 1, 0)] }

theorem signTB_agree {s₁ s₂ : State} (h₁ : signX86_64B.pre s₁) (h₂ : signX86_64B.pre s₂)
    (hp : signX86_64B.pub s₁ s₂) : VG.X86_64.Taint.Agree signTB s₁ s₂ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hp
  have wf : ∀ {s : State}, signX86_64B.pre s → Taint.Wf signTB s := fun hs => by
    obtain ⟨-, hw, hd, -, -, -, -, -, -, -, -, ho, hsc, -⟩ := hs
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun p hp => ?_⟩
    · rw [hw]; exact .cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)
    · rw [hw]; exact List.pairwise_pair.mpr hd
    · rw [hw]; intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · show 96 ≤ 2 ^ 64; decide
      · show 8192 ≤ 2 ^ 64; decide
    · simp only [signTB, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Taint.region, hw, List.getD_cons_succ, List.getD_cons_zero, BitVec.add_zero]
  refine ⟨⟨fun r hr => ?_, fun hf => (by cases hf)⟩, fun _ => ?_, wf h₁, wf h₂, fun _ h => (by cases h),
    fun _ h => (by cases h), Taint.noLo, Taint.noXr⟩
  · have hr' := RegSet.mem_ofList.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h0
  · rw [h₁.2.1, h₂.2.1, h1, h5]

/-- Constant time of the woven sign, inlined (no calls), by `rbound`: the offsets the products keep in slots
bound their stores. -/
theorem sign_ct_inline : ConstantTime isa signX86_64B.pre signX86_64B.pub signP384.inlineAll := by
  refine ConstantTime.of_sharedUnknowns (Code.noCalls_inlineAll sign_inlineOk)
    (fun s u h => by simp only [State.patch, overlay_self]; exact h)
    (fun s₁ s₂ u h => by simp only [State.patch, overlay_self]; exact h) ?_
  refine VG.Taint.constantTime (A := rbound ["VG_P384_HCOMB64", "VG_P384_HCOMB4T"]) (RTaint.startB signTB 2, [])
    (fun s₁ s₂ h₁ h₂ ⟨hp, hu⟩ => RTaint.startB_agree (signTB_agree h₁ h₂ hp) (fun n hn => ?_) hp.1 hu
      (by rw [h₁.2.1, h₂.2.1, hp.2.1, hp.2.2.2.2.2.1]) (fun h => by cases h)) (by taint_decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact hp.2.2.2.2.2.2 _ (gtab_mem_consts (c := p384b) rfl)
  · exact hp.2.2.2.2.2.2 _ (hcols_mem_consts (c := p384b) rfl)

/-- Constant time of the woven sign, with its calls. -/
theorem sign_ct (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hI : InvSounds) :
    ConstantTime isa (signX86_64B.clearN 2).pre signX86_64B.pub signP384 :=
  ct_of_inlineAll sign_inlineOk (by decide) (fun s hs => (sign_x86 hL hO hI s hs).imp fun _ ⟨s', h, _⟩ => ⟨s', h⟩)
    (fun _ _ h => h.1) sign_ct_inline

/-- The output is apart from the calls' return addresses. -/
theorem post_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) (hp : signX86_64.post s b) :
    signX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 96) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

/-- The output is apart from the calls' return addresses. -/
theorem post_patchS (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64S.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) (hp : signX86_64S.post s b) :
    signX86_64S.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 96) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64S, signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

/-- The output is apart from the calls' return addresses. -/
theorem post_patchB (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64B.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) (hp : signX86_64B.post s b) :
    signX86_64B.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 96) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64B, signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 16 bytes below `rsp`. -/
theorem sign_call_x86 (hL : Law Spec.P384.curve)
    (hO : PrimeOrder Spec.P384.curve) (hI : InvSounds) (s : State) (hs : signX86_64B.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) :
    ∃ t s', Exec isa signP384 s t s' ∧ abiPreserved s s' ∧ signX86_64B.post s s' :=
  ok_of_inlineAll (k := signX86_64B) sign_inlineOk (by decide) (sign_x86 hL hO hI)
    (fun s b hv u hs hc hp => post_patchB s b hv u hs hc hp) s ⟨hs, hc⟩

end VG.Proof.Ecdsa.X86_64.P384
