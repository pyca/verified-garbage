module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P521.X86_64.Shared
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Lit
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.P521.X86_64.TaintSums
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.P521.Order
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Lit
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSums
meta import VerifiedGarbage.Proof.P521.Prime
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
public import VerifiedGarbage.Spec.Ecdsa.P521
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.Ecdsa.P521
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Contract
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Sig
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.P521.Comb75
public import VerifiedGarbage.Proof.P521.HComb64
public import VerifiedGarbage.Proof.P521.HComb64Safe
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulBaseH
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.TCB.Sig
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.P521.Comb75
meta import VerifiedGarbage.Proof.P521.HComb64
meta import VerifiedGarbage.Proof.Framework.Omega

/-! ### `Ecdsa.X86_64.P521.Tables`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-521 on x86-64: the comb's tables in a static

What the contracts of the functions that run the comb say of its tables
(`TblHeld`): held at the address of the static `VG_P521_COMB`, not wrapping
around, and apart from the writable regions and the return address; their
length (`p521W_length`, from the tables' shape alone) and region
(`p521_constRegions`); and a memory holding them, for the contracts'
witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P521

open VG VG.X86_64
open VG.Impl.Ecdsa.X86_64 (p521 CombData)

/-- P-521's comb. -/
abbrev p521d : CombData := ⟨7, Impl.P521.p521Comb75, Impl.P521.p521Comb75Start, "VG_P521_COMB", true, false⟩

/-- The words of P-521's tables. -/
abbrev p521W : List (BitVec 64) := p521.combWords p521d

theorem p521_combConsts : p521.combConsts = [("VG_P521_COMB", p521W)] := rfl

/-- The comb's tables at the static `VG_P521_COMB`, held, not wrapping around,
and apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < p521W.length, s.mem.readW (s.syms "VG_P521_COMB" + BitVec.ofNat 64 (8 * i)) 64 = p521W.getD i 0) ∧
  (s.syms "VG_P521_COMB").toNat + 691200 ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P521_COMB", 691200⟩ r

theorem p521_tbl_len : Impl.P521.p521Comb75.length = 75 :=
  Proof.P521.p521Comb75_length

theorem p521_tbl_lenH : ∀ j < 75, (Impl.P521.p521Comb75.getD j []).length = 64 :=
  Proof.P521.p521Comb75_rows

/-- `p521W` has `75 · 64 · 18` words. -/
theorem p521W_length : p521W.length = 86400 :=
  (Proof.Weierstrass.tcombWords_length (n := p521.n) (R := p521.R) (p := p521.C.p)
    (H := 64) (tbl := Impl.P521.p521Comb75) p521_tbl_len p521_tbl_lenH).trans rfl

theorem constRegions_single (f : String → BitVec 64) (n : String) (w : List (BitVec 64)) :
    Abi.constRegions f [(n, w)] = [⟨f n, 8 * w.length⟩] := rfl

/-- The tables' region, `8 · 86400` bytes at the static's address. The proofs
rewrite with this rather than unfold `Abi.constRegions`: the kernel evaluates
closed arithmetic such as `8 * p521W.length` when it compares two forms of
it, which would build the tables' 86400 words. -/
theorem p521_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P521_COMB", p521W)] = [⟨f "VG_P521_COMB", 691200⟩] := by
  rw [constRegions_single, p521W_length]

/-- The memory of the contracts' witnesses: the tables at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem 0x100000 p521W

theorem satMem_held : ∀ i < p521W.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p521W.getD i 0 := by
  unfold satMem
  exact constMem_held _ _ (by rw [p521W_length]; omega_using [])

/-! The signed comb's table (`p521s`, `Impl.P521.hcomb64`), as the comb's. -/

open VG.Impl.Ecdsa.X86_64 (p521s p521h)

/-- The words of the signed comb's table. -/
abbrev p521sW : List (BitVec 64) := p521s.combWords p521h.d

theorem p521s_combConsts : p521s.combConsts = [("VG_P521_HCOMB64", p521sW)] := rfl

/-- The signed comb's table at the static `VG_P521_HCOMB64`, held, not
wrapping around, and apart from the regions `wr`. -/
def TblHeldS (s : State) (wr : List Region) : Prop :=
  (∀ i < p521sW.length, s.mem.readW (s.syms "VG_P521_HCOMB64" + BitVec.ofNat 64 (8 * i)) 64 = p521sW.getD i 0) ∧
  (s.syms "VG_P521_HCOMB64").toNat + 101376 ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P521_HCOMB64", 101376⟩ r

/-- `p521sW` has `22 · 32 · 18` words. -/
theorem p521sW_length : p521sW.length = 12672 :=
  (Proof.Weierstrass.tcombWords_length (n := p521s.n) (R := p521s.R) (p := p521s.C.p) (H := 32)
    (tbl := Impl.P521.hcomb64) (Proof.Weierstrass.hamb_shape_of_check Proof.P521.hcomb64Checks).1
    (Proof.Weierstrass.hamb_shape_of_check Proof.P521.hcomb64Checks).2).trans rfl

/-- The table's region, `8 · 12672` bytes at the static's address. -/
theorem p521s_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P521_HCOMB64", p521sW)] = [⟨f "VG_P521_HCOMB64", 101376⟩] := by
  rw [constRegions_single, p521sW_length]

/-- The memory of the contracts' witnesses: the table at `0x100000`. -/
@[irreducible] def satMemS : Mem := constMem 0x100000 p521sW

theorem satMemS_held : ∀ i < p521sW.length,
    satMemS.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p521sW.getD i 0 := by
  unfold satMemS
  exact constMem_held _ _ (by rw [p521sW_length]; omega_using [])

end VG.Proof.Ecdsa.X86_64.P521

end

end

/-! ### `Ecdsa.X86_64.P521.Contract`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-521 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.P521.inst` for x86-64, under the
calling convention with the comb's tables (`Abi.withConsts p521.combConsts`),
by name: `vg_ecdsa_p521_sign(out = rdi, d = rsi, digest = rdx, k = rcx,
scratch = r8)`, the result in `eax`, and the tables at the address of the
static `VG_P521_COMB`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P521

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.X86_64 (p521)

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.P521.curve (ofBytes (bytesAt m d 66)) (hashToInt Spec.P521.curve (bytesAt m digest 66))
    (ofBytes (bytesAt m k 66))

def signX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 132⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let digest : Region := ⟨s.gpr .rdx, 66⟩
    let k : Region := ⟨s.gpr .rcx, 66⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P521_COMB", 691200⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 132 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld s [out, scratch, ret]
  post s s' :=
    match sig s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 132 = encode Spec.P521.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 132 = List.replicate 132 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.syms "VG_P521_COMB" = s₂.syms "VG_P521_COMB"

/-- `signX86_64` with the signed comb's table at the static
`VG_P521_HCOMB64`: the contract of `vg_ecdsa_p521_sign` (`p521s`). -/
def signX86_64S : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 132⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let digest : Region := ⟨s.gpr .rdx, 66⟩
    let k : Region := ⟨s.gpr .rcx, 66⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P521_HCOMB64", 101376⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 132 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeldS s [out, scratch, ret]
  post := signX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.syms "VG_P521_HCOMB64" = s₂.syms "VG_P521_HCOMB64"

end VG.Proof.Ecdsa.X86_64.P521

end

end

/-!
# ECDSA over P-521 on x86-64: `Verified`

P-521 is a curve the proof supports (`p521_ok`, and `Law` for its group law,
its comb's tables and `InvSounds` for its inversions, which the registration
file supplies: `Proof.P521.law`, `Proof.P521.combOk75` and the variant's
`inv`), so `sign_ok` gives the contract's postcondition;
the callee-saved registers are restored, `rsp` is never written, and every
store is to `out` or `scratch`, which the return address is apart from
(`abiPreserved`). Constant time by taint tracking with the address of the
comb's static public (`taintSym`): the only branches are on loop counters,
and every address is an argument or the static's address plus a constant or
a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p521_nBits : Spec.Ecdsa.nBits p521.C = 521 := by
  show Spec.P521.curve.n.log2 + 1 = 521
  have h1 : 520 ≤ Spec.P521.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.P521.curve.n.log2 < 521 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- A hash of `66` bytes drops its last 7 bits. -/
theorem p521_sh : p521.sh = 7 := by
  unfold Cfg.sh
  rw [p521_nBits]
  rfl

theorem p521_ok (hI : InvSounds) : CfgOk p521 where
  n0 := by decide
  n10 := by decide
  onG := Proof.P521.onCurve_G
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
  mask _ := ⟨by decide, by decide⟩
  sh := by rw [p521_sh]; decide
  comb d h := by cases h; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide⟩
  inv _ := ⟨by decide, @hI _ _ Proof.P521.p_prime,
    InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  inv_n _ := ⟨@hI _ p521.C.n_ne_zero Proof.P521.n_prime, InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ h := absurd h (by decide)

theorem p521_tbls (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) :
    CombTbls p521 := ⟨fun d h => by cases h; exact ⟨hT, fun _ => Proof.P521.booth hL rfl rfl⟩, fun _ h => by cases h⟩

theorem pre_of {s : State} (h : signX86_64.pre s) : Pre p521 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p521_combConsts, p521_constRegions, show p521.C.len = 66 from rfl]; simp only [
    List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, p521_combConsts]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · simp only [p521_constRegions, List.mem_singleton] at ht; subst ht
    refine ⟨fit, fun r hr => hdw r ?_⟩
    rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- `[k]G` is a call of `vg_p521_mul_base`, which calls the products. -/
theorem p521_mulBase : MulBaseOkI p521 :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! ## The signature: `p521s`, `[k]G` by the signed comb -/

/-- A hash of `66` bytes drops its last 7 bits. -/
theorem p521s_sh : p521s.sh = 7 := by
  unfold Cfg.sh
  rw [show Spec.Ecdsa.nBits p521s.C = 521 from p521_nBits]
  rfl

theorem p521s_ok (hI : InvSounds) : CfgOk p521s where
  n0 := by decide
  n10 := by decide
  onG := Proof.P521.onCurve_G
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
  mask _ := ⟨by decide, by decide⟩
  sh := by rw [p521s_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ Proof.P521.p_prime,
    InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  inv_n _ := ⟨@hI _ p521s.C.n_ne_zero Proof.P521.n_prime, InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ h => by cases h
  am3 := by unfold AM3; decide +kernel
  even _ h := absurd h (by decide)

theorem p521s_c0 : p521s.hcombC0 p521h.d p521h.s = Proof.P521.hc0 := by decide +kernel

theorem p521s_N : p521s.hcombN p521h.d p521h.s = 528 := by decide +kernel

theorem p521s_nc : p521s.hcombNc p521h.d p521h.s = 22 := by decide +kernel

/-- What the proof of `vg_p521_mul_base` needs of the signed comb: none of its
additions fails for any `k < n` but `986863` and `n - 986863`
(`Proof.P521.hcomb64Safe`), whose results it sets. -/
theorem p521s_hfacts (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) :
    HCombJFacts p521s p521h (ptN Spec.P521.curve Proof.P521.hcomb6P) where
  hamb := by rw [p521s_nc]; exact Proof.P521.hcomb64Ok hL
  gtab := rfl
  s2 := by decide
  sa := by decide
  w := by decide
  nc := by rw [p521s_nc]; decide
  N := by decide +kernel
  N8 := by rw [p521s_N]; decide
  nlt := by decide +kernel
  am3 := fun _ => by unfold AM3; decide +kernel
  ord := hO
  fix f hf := by
    simp only [p521h, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P521.mulGk hL⟩
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P521.mulNGk hL⟩
  hsafe k hk hf := by
    rw [p521s_c0, p521s_N, p521s_nc]
    exact Proof.P521.hcomb64Safe hk (fun h => hf _ List.mem_cons_self h.symm)
      (fun h => hf _ (List.mem_cons_of_mem _ List.mem_cons_self) h.symm)

theorem p521s_tbls (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) : CombTbls p521s := by
  refine ⟨fun _ h => (by cases h), fun _ h => ?_⟩
  cases h
  exact ⟨_, p521s_hfacts hL hO⟩

theorem preS_of {s : State} (h : signX86_64S.pre s) : Pre p521s s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p521s_combConsts, p521s_constRegions, show p521s.C.len = 66 from rfl]; simp only [
    List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, p521s_combConsts]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · simp only [p521s_constRegions, List.mem_singleton] at ht; subst ht
    refine ⟨fit, fun r hr => hdw r ?_⟩
    rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- `[k]G` is a call of `vg_p521_mul_base`, by the signed comb, which calls
the products of its additions. -/
theorem p521s_mulBase : MulBaseOkI p521s :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem sign_checks : signP521.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested three deep (`vg_p521_mul_base` calls the
products), checked once for every theorem that needs it. -/
theorem sign_inlineOk : signP521.InlineOkN 3 = true := Code.inlineOkN_of_B sign_checks

/-- The signature inlined at every depth is the code the proofs run. -/
theorem sign_inlineAll : (signP521.joinCallsTo "vg_divsteps14").inlineAll = signI p521s := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`tailX`). -/
private theorem sign_tailX : tailX (signP521.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

theorem sign_x86 (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve)
    (hI : InvSounds) (s : State)
    (hs : signX86_64S.pre s) :
    ∃ t s', Exec isa signP521.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okI (c := p521s) (p521s_ok hI).toBaseCfgOk hL (p521s_tbls hL hO) (preS_of hs)
    p521s_mulBase (by have hx := sign_tailX; rw [sign_inlineAll] at hx; exact hx)
  replace he := SameRuns.of_joinCallsTo sign_inlineAll _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk
  have hmx : signP521.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks))
  have hfp := Code.clobbers_of_allInstrs (r := .rbp) (c := signP521.inlineAll)
    (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks)))
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr hfp he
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

/-- Constant time by taint tracking, which follows the calls: `rsp` is
public, as the return addresses they store are. -/
theorem sign_ct : ConstantTime isa signX86_64S.pre signX86_64S.pub signP521 := by
  obtain ⟨_, hc⟩ : ∃ h, ((taintSym ["VG_P521_HCOMB64"]).check
      (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) signP521 h).isSome = true := by
    taint_decide_sum [Proof.P521.X86_64.combHLSum, Proof.P521.X86_64.invPSumS]
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_HCOMB64"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) ?_ hc
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

/-- The output is apart from the calls' return addresses. -/
theorem post_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : signX86_64.post s b) :
    signX86_64.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 132) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

/-- The output is apart from the calls' return addresses. -/
theorem post_patchS (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64S.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : signX86_64S.post s b) :
    signX86_64S.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 132) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64S, signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

theorem signS_inlineOk : signP521S.InlineOkN 3 = true := by lit_decide

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 24 bytes below `rsp`. -/
theorem sign_call_x86 (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve)
    (hI : InvSounds) (s : State) (hs : signX86_64S.pre s) (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signP521S s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' :=
  ok_of_inlineAll (k := signX86_64S) signS_inlineOk (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86 hL hO hI s hs; ⟨t, s', (Proof.P521.X86_64.Shared.same signP521) _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patchS s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signP521` is. -/
theorem signS_ct (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve)
    (hI : InvSounds) : ConstantTime isa (signX86_64S.clearN 3).pre signX86_64S.pub signP521S :=
  ConstantTime.outlined sign_inlineOk signS_inlineOk (Proof.P521.X86_64.Shared.same signP521) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86 hL hO hI s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct _ _ _ _ _ _ h₁.1 h₂.1

end VG.Proof.Ecdsa.X86_64.P521
