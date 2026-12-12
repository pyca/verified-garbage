module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Proof.P224.HComb
import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Lit
import VerifiedGarbage.Proof.P224.Point
import VerifiedGarbage.Proof.P224.Prime
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
meta import VerifiedGarbage.Proof.P224.HComb
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Lit
meta import VerifiedGarbage.Proof.P224.Point
meta import VerifiedGarbage.Proof.P224.Prime
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Spec.Ecdsa.P224
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.Ecdsa.P224
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Contract
public import VerifiedGarbage.Impl.Ecdsa.P224.X86_64
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Sig
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Impl.Ecdsa.P224.X86_64
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.TCB.Sig
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Framework.Omega

/-! ### `Ecdsa.X86_64.P224.Tables`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-224 on x86-64: the comb's tables in a static

What the contracts of the functions that run the comb say of its tables
(`TblHeld`): held at the address of the static `VG_P224_HCOMB`, not wrapping
around, and apart from the writable regions and the return address; their
length (`p224W_length`, from the tables' shape alone); and a memory holding
them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P224

open VG VG.X86_64
open VG.Impl.Ecdsa.X86_64 (p224 p224HComb)

/-- The words of P-224's tables, the signed comb's. -/
abbrev p224W : List (BitVec 64) := p224.combWords p224HComb

theorem p224_combConsts : p224.combConsts = [("VG_P224_HCOMB", p224W)] := rfl

/-- The comb's tables at the static `VG_P224_HCOMB`, held, not wrapping around,
and apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < p224W.length, s.mem.readW (s.syms "VG_P224_HCOMB" + BitVec.ofNat 64 (8 * i)) 64 = p224W.getD i 0) ∧
  (s.syms "VG_P224_HCOMB").toNat + 8 * p224W.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P224_HCOMB", 8 * p224W.length⟩ r

theorem p224_tbl_len : Impl.P224.hcomb.length = 16 := by decide

theorem p224_tbl_lenH : ∀ j < 16, (Impl.P224.hcomb.getD j []).length = 64 := by decide +kernel

/-- `p224W` has `16 · 64 · 8` words. -/
theorem p224W_length : p224W.length = 8192 :=
  (Proof.Weierstrass.tcombWords_length (n := p224.n) (R := p224.R) (p := p224.C.p)
    (H := 64) (tbl := Impl.P224.hcomb) p224_tbl_len p224_tbl_lenH).trans rfl

theorem constRegions_single (f : String → BitVec 64) (n : String) (w : List (BitVec 64)) :
    Abi.constRegions f [(n, w)] = [⟨f n, 8 * w.length⟩] := rfl

/-- The tables' region, `8 · 8192` bytes at the static's address. The proofs
rewrite with this rather than unfold `Abi.constRegions`: the kernel evaluates
closed arithmetic such as `8 * p224W.length` when it compares two forms of
it, which would build the tables' 8192 words. -/
theorem p224_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P224_HCOMB", p224W)] = [⟨f "VG_P224_HCOMB", 65536⟩] := by
  rw [constRegions_single, p224W_length]

/-- The memory of the contracts' witnesses: the tables at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem 0x100000 p224W

theorem satMem_held : ∀ i < p224W.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p224W.getD i 0 := by
  unfold satMem
  exact constMem_held _ _ (by rw [p224W_length]; omega_using [])

end VG.Proof.Ecdsa.X86_64.P224

end

end

/-! ### `Ecdsa.X86_64.P224.Contract`, which only this module used -/

section

/-!
# ECDSA over P-224 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.P224.inst` for x86-64, under the
calling convention with the comb's tables (`Abi.withConsts p224.combConsts`),
by name: `vg_ecdsa_p224_sign(out = rdi, d = rsi, digest = rdx, k = rcx,
scratch = r8)`, the result in `eax`, and the tables at the address of the
static `VG_P224_HCOMB`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P224

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.X86_64 (p224)

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.P224.curve (ofBytes (bytesAt m d 28)) (hashToInt Spec.P224.curve (bytesAt m digest 28))
    (ofBytes (bytesAt m k 28))

def signX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 56⟩
    let d : Region := ⟨s.gpr .rsi, 28⟩
    let digest : Region := ⟨s.gpr .rdx, 28⟩
    let k : Region := ⟨s.gpr .rcx, 28⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P224_HCOMB", 8 * p224W.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 56 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld s [out, scratch, ret]
  post s s' :=
    match sig s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 56 = encode Spec.P224.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 56 = List.replicate 56 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.syms "VG_P224_HCOMB" = s₂.syms "VG_P224_HCOMB"

end VG.Proof.Ecdsa.X86_64.P224

end

end

/-!
# ECDSA over P-224 on x86-64: `Verified`

P-224 is a curve the proof supports (`p224_ok`, and `Law` for its group law,
its signed comb's tables (`p224_hcomb`) and `InvSounds` for its inversions,
which the registration file supplies: `Proof.P224.law` and the variant's
`inv`), so `sign_ok` gives the contract's
postcondition; the callee-saved registers are restored, `rsp` is never
written, and every store is to `out` or `scratch`, which the return address
is apart from (`abiPreserved`). Constant time by taint tracking with the
address of the comb's static public (`taintSym`): the only branches are on
loop counters, and every address is an argument or the static's address
plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P224

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p224_nBits : Spec.Ecdsa.nBits p224.C = 224 := by
  show Spec.P224.curve.n.log2 + 1 = 224
  have h1 : 223 ≤ Spec.P224.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.P224.curve.n.log2 < 224 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- No bit of a hash of `28` bytes is dropped. -/
theorem p224_sh : p224.sh = 0 := by
  unfold Cfg.sh
  rw [p224_nBits]
  rfl

theorem p224_ok (hI : InvSounds) : CfgOk p224 where
  n0 := by decide
  n10 := by decide
  onG := Proof.P224.onCurve_G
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
  sh := by rw [p224_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.P224.curve.p
    rw [show Spec.P224.curve.p = 26959946667150639794667015087019630673557916260026308143510066298881 by decide +kernel]
    exact Proof.P224.prime_26959946667150639794667015087019630673557916260026308143510066298881),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p224.C.n_ne_zero Proof.P224.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

theorem p224_tbls : CombTbls p224 := ⟨fun _ h => (by cases h), fun _ h => by cases h⟩

/-- The signed comb: 16 combs of 7 teeth in 2 rounds, `N = 224` bits, its tables
checked by `Proof.P224.hcombOk`. -/
theorem p224_hcomb (hL : Law Spec.P224.curve) :
    HCombOk p224 p224HComb 2 (ptN Spec.P224.curve Proof.P224.hcombP) :=
  ⟨Proof.P224.hcombOk hL, by decide, by decide, by decide, by decide, by decide, by decide, by decide +kernel,
    by decide⟩

theorem pre_of {s : State} (h : signX86_64.pre s) : Pre p224 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p224_combConsts, show p224.C.len = 28 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, p224_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- `[k]G` is a call of `vg_p224_mul_base`, which calls its comb's addition
(`vg_p224_comb_add`): the signed comb (`mulBaseH_ok`). -/
theorem p224_mulBase (hL : Law Spec.P224.curve) (hI : InvSounds) : MulBaseOkI p224 :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun _ d hd => by
    cases hd
    intro _ _ hs hmp hz hTM hout
    rw [mulBaseBody_hamb (st := 1) rfl rfl rfl]
    exact mulBaseH_ok (p224_ok hI).toBaseCfgOk hL (p224_ok hI).am3 (p224_hcomb hL) (by decide) (by decide) hs hmp hz hTM hout⟩

/-- `InlineOkN`, calls nested two deep (`vg_p224_mul_base` calls the comb's
addition), checked once for every theorem that needs it. -/
theorem sign_inlineOk : signP224.InlineOkN 2 = true := by lit_decide

/-- The signature inlined at every depth is the code the proofs run. -/
theorem sign_inlineAll : signP224.inlineAll = signI p224 := by kernel_rfl

theorem sign_x86 (hL : Law Spec.P224.curve) (hI : InvSounds) (s : State)
    (hs : signX86_64.pre s) :
    ∃ t s', Exec isa signP224.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okI (p224_ok hI).toBaseCfgOk hL p224_tbls (pre_of hs) (p224_mulBase hL hI)
  rw [← sign_inlineAll] at he
  have hok := sign_inlineOk
  have hsp := Code.clobbers_rsp_of_inlineOkN hok
  have hmx : signP224.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true :=
    Code.allInstrs_inlineAll (by lit_decide)
  have F := (Exec.regions he (Code.noCalls_inlineAll hok)).2.2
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

/-- `signP224` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def signP224Erased : Prog isa := Code.erase signP224

materialize_shared signP224Erased

/-- Constant time by taint tracking, which follows the calls: `rsp` is
public, as the return addresses they store are. -/
theorem sign_ct : ConstantTime isa signX86_64.pre signX86_64.pub signP224 :=
  VG.Taint.constantTime_mapBlocks (c' := signP224Erased) (taintSym_eraseInv ["VG_P224_HCOMB"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩)
    rfl (by taint_decide)

/-- The output is apart from the calls' return addresses. -/
theorem post_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) (hp : signX86_64.post s b) :
    signX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 56) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 16 bytes below `rsp`. -/
theorem sign_call_x86 (hL : Law Spec.P224.curve) (hI : InvSounds) (s : State) (hs : signX86_64.pre s) (hc : Clear (holeN (s.gpr .rsp) 2) s) :
    ∃ t s', Exec isa signP224 s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  ok_of_inlineAll (k := signX86_64) sign_inlineOk (by decide) (sign_x86 hL hI)
    (fun s b hv u hs hc hp => post_patch s b hv u hs hc hp) s ⟨hs, hc⟩

end VG.Proof.Ecdsa.X86_64.P224
