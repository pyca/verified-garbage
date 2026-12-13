module

public import VerifiedGarbage.Impl.Dsa.Layout
public import VerifiedGarbage.Proof.Bignum.AArch64.Called
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTDefs
public import VerifiedGarbage.Proof.Dsa.AArch64.Frame
public import VerifiedGarbage.Proof.Dsa.AArch64.ProductCT
import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTExp
import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTSetupLoad
import VerifiedGarbage.Proof.Dsa.AArch64.EncodePower
import VerifiedGarbage.Proof.Dsa.AArch64.Exponent
import VerifiedGarbage.Proof.Dsa.AArch64.Load
import VerifiedGarbage.Proof.Dsa.AArch64.Prepare
import VerifiedGarbage.Proof.Dsa.AArch64.SetupCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Impl.Dsa.Layout
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTDefs
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTExp
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTSetupLoad
meta import VerifiedGarbage.Proof.Dsa.AArch64.Frame
meta import VerifiedGarbage.Proof.Dsa.AArch64.Load
meta import VerifiedGarbage.Proof.Dsa.AArch64.Prepare
meta import VerifiedGarbage.Proof.Dsa.AArch64.SetupCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TaintBatch

/-! # Constant-time components of DSA exponentiation -/

@[expose] public section

namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Rsa.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Impl.Dsa.AArch64

/-- Encoding the base does not branch on or address memory by its value. -/
theorem encodePower_ct (M : Mont) :
    RelCT isa (Two (Reduced [aR2, aOne])) (Arithmetic.encodePower M.mm) (fun _ _ => True) := by
  unfold Arithmetic.encodePower
  apply RelCT.seq (mont_step_ct M (by unfold MmUse; decide) [aR2, aOne] (by decide) (by decide))
  apply RelCT.seq (mont_step_ct M (by unfold MmUse; decide) [aY, aR2, aOne] (by decide) (by decide))
  exact two_map (fun p : ProductPublic => p.layout.ws)
    (fun p _ h => ⟨_, h.1.good, p.fits⟩)
    (copyArr_ct (o := Crt.aXc) (a := aXm) (by decide) (by decide) (by taint_decide))

/-- The shared secret-exponent loop with DSA's parent-header argument slots.
The byte values are secret; the pointer, length and workspace layout are public. -/
theorem exponent_ct (M : Mont) : ExpCT M VG.Impl.Dsa.Layout.arg2 VG.Impl.Dsa.Layout.arg2Len :=
  crtExpLoop_ct M (by taint_decide)

/-- The caller fixes addresses, widths and modulus; exponent and base values
remain existential in the relational preconditions. -/
structure PowerPublic where
  bytes : BPub
  minv : BitVec 64
  modulus : Nat
  lower : 2 ≤ bytes.x.wx
  fits : bytes.x.wx ≤ bytes.x.w
  upper : bytes.x.w < 2 ^ 30
  greater : 1 < modulus
  odd : modulus % 2 = 1

def PowerPublic.product (p : PowerPublic) : ProductPublic :=
  ⟨⟨off p.bytes.x.B p.bytes.x.o, slot p.bytes.x.wx 8, p.bytes.x.wx, p.minv⟩,
    p.modulus, Nat.le_refl _, p.lower, by change p.bytes.x.wx < 2 ^ 31; have := p.fits; have := p.upper; omega_arith⟩

/-- Common buffer and modulus facts for the power core. -/
def PowerInputs (p : PowerPublic) (eb : List Byte) (s : State) : Prop :=
  SubCtx s p.bytes.x.B p.bytes.x.Z p.bytes.x.o p.bytes.x.w p.bytes.x.wx p.minv ∧
  ModCtx s (off p.bytes.x.B p.bytes.x.o) (slot p.bytes.x.wx 8) p.bytes.x.wx p.minv p.modulus ∧
  wv s.mem (off p.bytes.x.B p.bytes.x.o) (slot p.bytes.x.wx aOne) p.bytes.x.wx = 1 ∧
  word s.mem p.bytes.x.B (8 * VG.Impl.Dsa.Layout.arg2) = p.bytes.ptr ∧
  word s.mem p.bytes.x.B (8 * VG.Impl.Dsa.Layout.arg2Len) = BitVec.ofNat 64 eb.length ∧
  eb.length = p.bytes.len ∧ 1 ≤ eb.length ∧ eb.length ≤ 1024 ∧
  Src s p.bytes.x.B p.bytes.x.Z p.bytes.ptr eb

def EncodedPre (p : PowerPublic) (s : State) : Prop :=
  ∃ (x : Nat) (eb : List Byte), PowerInputs p eb s ∧
    wv s.mem (off p.bytes.x.B p.bytes.x.o) (slot p.bytes.x.wx Crt.aXc) p.bytes.x.wx =
      x * 2 ^ (64 * p.bytes.x.wx) % p.modulus ∧
    wv s.mem (off p.bytes.x.B p.bytes.x.o) (slot p.bytes.x.wx aY) p.bytes.x.wx =
      2 ^ (64 * p.bytes.x.wx) % p.modulus

/-- Exponentiation and decoding together have a secret-independent trace. -/
theorem encodedPower_ct (M : Mont) : RelCT isa (Two EncodedPre)
    (Arithmetic.encodedPower M.mm VG.Impl.Dsa.Layout.arg2 VG.Impl.Dsa.Layout.arg2Len)
    (fun _ _ => True) := by
  unfold Arithmetic.encodedPower
  refine RelCT.seq (two_post (Ψ := fun p s => GoodW p.bytes.x.ws s)
    (two_map (fun p : PowerPublic => p.bytes) ?_ (exponent_ct M)) ?_)
    (two_map (fun p : PowerPublic => p.bytes.x.ws) (fun _ _ h => h)
      (M.ct (by unfold MmUse; decide)))
  · intro p s ⟨x, eb, ⟨hc, hm, _, hp, hl, hlen, h1, h2, hs⟩, hx, hy⟩
    refine ⟨p.minv, p.modulus, x, 1, eb, hc, p.lower, p.fits, p.upper,
      hm.modulus, hm.inverse, p.odd, ?_, ?_, ?_, ?_, by decide, by decide,
      hp, hl, hlen, h1, h2, hs⟩
    · rw [hx]; exact Nat.mod_lt _ (by have := p.greater; omega_using [this])
    · rw [hx, Nat.mod_mod]
    · rw [hy]; exact Nat.mod_lt _ (by have := p.greater; omega_using [this])
    · rw [hy, Nat.mod_mod, Nat.one_mul]
  · intro p s ⟨x, eb, ⟨hc, hm, _, hp, hl, _, h1, h2, hs⟩, hx, hy⟩
    refine WP.mono (expLoop_ok M (x := x) hc p.lower p.fits p.upper hm.modulus hm.inverse p.odd
      (by rw [hx]; exact Nat.mod_lt _ (by have := p.greater; omega_using [this]))
      (by rw [hx, Nat.mod_mod])
      (by rw [hy]; exact Nat.mod_lt _ (by have := p.greater; omega_using [this]))
      (by rw [hy, Nat.mod_mod]) (by decide) (by decide) hp hl h1 h2 hs)
      fun t ⟨ht, _⟩ => ⟨p.minv, ht.good, Nat.le_refl _⟩

/-- Prepared ordinary bases for the complete encode/exponentiate/decode core. -/
def PowerCorePre (p : PowerPublic) (s : State) : Prop :=
  ∃ eb : List Byte, PowerInputs p eb s ∧
    wv s.mem (off p.bytes.x.B p.bytes.x.o) (slot p.bytes.x.wx aR2) p.bytes.x.wx =
      2 ^ (128 * p.bytes.x.wx) % p.modulus

/-- The whole power core is constant time for secret bases and exponents. -/
theorem powerCore_ct (M : Mont) : RelCT isa (Two PowerCorePre)
    (Arithmetic.powerCore M.mm VG.Impl.Dsa.Layout.arg2 VG.Impl.Dsa.Layout.arg2Len)
    (fun _ _ => True) := by
  unfold Arithmetic.powerCore
  refine RelCT.seq (two_post (Ψ := EncodedPre)
    (two_map (fun p : PowerPublic => p.product) ?_ (encodePower_ct M)) ?_)
    (encodedPower_ct M)
  · intro p s ⟨eb, ⟨_, hm, hone, _⟩, hr2⟩
    refine ⟨hm, ?_⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · dsimp only [PowerPublic.product]
      rw [hr2]; exact Nat.mod_lt _ (by have := p.greater; omega_using [this])
    · dsimp only [PowerPublic.product]
      rw [hone]; exact p.greater
  · intro p s ⟨eb, ⟨hc, hm, hone, hp, hl, hlen, h1, h2, hs⟩, hr2⟩
    rw [show 128 * p.bytes.x.wx = 64 * p.bytes.x.wx + 64 * p.bytes.x.wx by omega_using [], Nat.pow_add] at hr2
    refine WP.mono (encodePower_ok M hm (Nat.le_refl _) p.lower
      (by have := p.fits; have := p.upper; omega_arith) p.greater p.odd rfl hr2 hone)
      fun t ⟨hmt, hx, hy, htone, hf, hk⟩ => ?_
    have hct := arrays_context hc hf (by decide) hk
    have hfw := arrays_work hf (by decide)
    exact ⟨_, eb, ⟨hct, hmt, htone, (work_parent hc hfw (by decide)).trans hp,
      (work_parent hc hfw (by decide)).trans hl, hlen, h1, h2, work_source hc hfw hk hs⟩, hx, hy⟩

end VG.Proof.Dsa.AArch64

end

/-! # Constant time of setup, load and complete DSA exponentiation -/

@[expose] public section

namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Dsa.Layout VG.Impl.Dsa.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64

structure PowerCallPublic extends PowerPublic where
  base : Addr
  baseLen : Nat
  width48 : bytes.x.wx ≤ 48
  basePositive : 1 ≤ baseLen
  baseFits : (baseLen + 7) / 8 ≤ bytes.x.wx
  expPositive : 1 ≤ bytes.len
  expLimit : bytes.len ≤ 1024

abbrev PowerCallPublic.x (p : PowerCallPublic) : XPub := p.bytes.x

def PowerCallBytes (p : PowerCallPublic) (s : State) : Prop := ∃ bb eb : List Byte,
  word s.mem p.x.B (8 * arg) = p.base ∧ word s.mem p.x.B (8 * argLen) = BitVec.ofNat 64 bb.length ∧
  word s.mem p.x.B (8 * arg2) = p.bytes.ptr ∧ word s.mem p.x.B (8 * arg2Len) = BitVec.ofNat 64 eb.length ∧
  bb.length = p.baseLen ∧ eb.length = p.bytes.len ∧
  Src s p.x.B p.x.Z p.base bb ∧ Src s p.x.B p.x.Z p.bytes.ptr eb

def PowerCallPre (p : PowerCallPublic) (s : State) : Prop :=
  SubCtx s p.x.B p.x.Z p.x.o p.x.w p.x.wx p.minv ∧
  ModCtx s (off p.x.B p.x.o) (slot p.x.wx 8) p.x.wx p.minv p.modulus ∧ PowerCallBytes p s

def PowerCallPrepared (p : PowerCallPublic) (s : State) : Prop := PowerCallPre p s ∧
  wv s.mem (off p.x.B p.x.o) (slot p.x.wx aOne) p.x.wx = 1 ∧
  wv s.mem (off p.x.B p.x.o) (slot p.x.wx aR2) p.x.wx = 2 ^ (128 * p.x.wx) % p.modulus

theorem PowerCallBytes.frame {p : PowerCallPublic} {s t : State} (h : PowerCallBytes p s)
    (hc : SubCtx s p.x.B p.x.Z p.x.o p.x.w p.x.wx p.minv)
    (hf : Frm (off p.x.B p.x.o) (workRanges p.x.wx) s.mem t.mem) (hk : Keep mmRegs s t) :
    PowerCallBytes p t := by
  obtain ⟨bb, eb, hp, hl, hep, hel, hbl, helen, hb, he⟩ := h
  exact ⟨bb, eb, (work_parent hc hf (by decide)).trans hp, (work_parent hc hf (by decide)).trans hl,
    (work_parent hc hf (by decide)).trans hep, (work_parent hc hf (by decide)).trans hel,
    hbl, helen, work_source hc hf hk hb, work_source hc hf hk he⟩

theorem powerCall_prepare (M : Mont) {p : PowerCallPublic} {s : State} (h : PowerCallPre p s) :
    WP isa (Arithmetic.constants M.mm) s (PowerCallPrepared p) := by
  refine WP.mono (prepare_ok M h.1 p.lower p.width48 p.greater p.odd h.2.1.modulus h.2.1.inverse)
    fun t ⟨hc, hm, hone, hr2, hf, hk⟩ => ?_
  exact ⟨⟨hc, hm, h.2.2.frame h.1 hf hk⟩, hone, hr2⟩

theorem powerCall_load {p : PowerCallPublic} {s : State} (h : PowerCallPrepared p s) :
    WP isa (Arithmetic.load aX arg argLen) s (PowerCorePre p.toPowerPublic) := by
  obtain ⟨⟨hc, hm, bb, eb, hp, hl, hep, hel, hbl, helen, hb, he⟩, hone, hr2⟩ := h
  have hb1 : 1 ≤ bb.length := hbl ▸ p.basePositive
  have hbw : (bb.length + 7) / 8 ≤ p.x.wx := hbl ▸ p.baseFits
  have hb31 : bb.length < 2 ^ 31 := by
    have hw48 : p.x.wx ≤ 48 := p.width48
    omega_using [hbw, hw48]
  refine WP.mono (load_ok hc p.lower p.fits p.upper (by decide) (by decide) (by decide) hp hl hb hb1 hb31 hbw)
    fun t ⟨hct, _, hf, hk⟩ => ?_
  have hfa : Arrays (off p.x.B p.x.o) p.x.wx [aX] s.mem t.mem :=
    Arrays.of_outside (List.mem_singleton_self aX) hf (Nat.le_refl _) (Nat.le_refl _)
  have hfw := arrays_work hfa (by decide)
  have hz := hc.good.scr.nowrap
  have hmt : ModCtx t (off p.x.B p.x.o) (slot p.x.wx 8) p.x.wx p.minv p.modulus := by
    refine ⟨hct.good, (hfa.wv_of_not_mem (by decide) (by decide) hz).trans hm.modulus, ?_⟩
    rw [hfa.word0_of_not_mem (by decide) (by decide) hz (by have := p.lower; omega_using [hb1, hbw])]
    exact hm.inverse
  refine ⟨eb, ⟨hct, hmt, (hfa.wv_of_not_mem (by decide) (by decide) hz).trans hone,
    (work_parent hc hfw (by decide)).trans hep, (work_parent hc hfw (by decide)).trans hel,
    helen, helen ▸ p.expPositive, helen ▸ p.expLimit, work_source hc hfw hk he⟩,
    (hfa.wv_of_not_mem (by decide) (by decide) hz).trans hr2⟩

theorem PowerCallPre.entered {p : PowerCallPublic} {s u : State} (e : Entered s u)
    (h : PowerCallPre p s) : PowerCallPre p u := by
  obtain ⟨hc, hm, bb, eb, h1, h2, h3, h4, h5, h6, hb, he⟩ := h
  exact ⟨subCtx_of_keep hc e.1 (by decide) e.2, modCtx_of_keep hm e.1 (by decide) e.2, bb, eb, by rw [e.2]; exact h1,
    by rw [e.2]; exact h2, by rw [e.2]; exact h3, by rw [e.2]; exact h4, h5, h6, src_of_keep hb e.1 e.2,
    src_of_keep he e.1 e.2⟩

theorem powerCall_ct (M : Mont) : RelCT isa (Two PowerCallPre)
    (Arithmetic.power M.mm arg argLen arg2 arg2Len) (fun _ _ => True) := by
  refine two_opaque (fun _ _ _ e h => h.entered e) ?_
  unfold Arithmetic.powerBody
  refine RelCT.seq (two_post (Ψ := PowerCallPrepared)
    (two_map (fun p : PowerCallPublic => p.toPowerPublic.product) (fun p s h =>
      ⟨h.2.1, p.width48, p.greater, p.odd⟩) (constants_ct M)) (fun _ _ h => powerCall_prepare M h)) ?_
  refine RelCT.seq (two_post (Ψ := fun p s => PowerCorePre p.toPowerPublic s)
    (two_map (fun p : PowerCallPublic => (⟨p.x, p.base, p.baseLen⟩ : BPub)) ?_
      (loadArr_ct (j := aX) (sp := arg) (sl := argLen) (by decide) (by taint_decide) (by taint_decide)))
    (fun _ _ h => powerCall_load h)) ?_
  · intro p s ⟨⟨hc, _, bb, _, hp, hl, _, _, hbl, _, hb, _⟩, _⟩
    refine ⟨p.minv, bb, hc, p.lower, p.fits, p.upper, by decide, by decide, by decide,
      hp, hl, hbl, hb, hbl ▸ p.basePositive, ?_, hbl ▸ p.baseFits⟩
    have hbw : (bb.length + 7) / 8 ≤ p.x.wx := hbl ▸ p.baseFits
    have hw48 : p.x.wx ≤ 48 := p.width48
    omega_using [hbw, hw48]
  · exact two_map PowerCallPublic.toPowerPublic (fun _ _ h => h) (powerCore_ct M)

end VG.Proof.Dsa.AArch64
