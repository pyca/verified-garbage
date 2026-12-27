module

public import VerifiedGarbage.Impl.MlDsa.X86.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.X86.Sample.Ball
public import VerifiedGarbage.Impl.MlDsa.X86.Sample.ExpandMask
public import VerifiedGarbage.Impl.MlDsa.X86.Sample.RejNtt
public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.Sample.ExpandMask
public import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
public import VerifiedGarbage.Proof.MlDsa.X86.Arith.Mul
public import VerifiedGarbage.Proof.MlDsa.X86.Arith.Ntt
public import VerifiedGarbage.Proof.MlDsa.X86.Arith.NttInv
public import VerifiedGarbage.Proof.MlDsa.X86.Pack.BitPack
public import VerifiedGarbage.Proof.MlDsa.X86.Pack.HintBase
public import VerifiedGarbage.Proof.MlDsa.X86.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.X86.Sample.RejNtt
public import VerifiedGarbage.Proof.MlDsa.X86.Sign.PhaseK
public import VerifiedGarbage.Proof.MlDsa.X86.Sign.Pre
public import VerifiedGarbage.Proof.MlDsa.X86.Sign.Prims
import Mathlib.Tactic.SplitIfs
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.Round.Decompose
import VerifiedGarbage.Proof.MlDsa.Sample.Word
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlDsa.X86.Sign.Local
import VerifiedGarbage.Proof.MlDsa.X86.Sign.PrimD
import VerifiedGarbage.Proof.MlDsa.X86.Sign.Words
import VerifiedGarbage.Proof.MlKem.X86.AddSub
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.X86.Leaf
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
import VerifiedGarbage.Proof.MlKem.X86.TopSeq
import VerifiedGarbage.Proof.Sha3.X86.Lit
meta import VerifiedGarbage.Impl.MlDsa.X86.Pack.Hint
meta import VerifiedGarbage.Impl.MlDsa.X86.Sample.ExpandMask
meta import VerifiedGarbage.Impl.MlDsa.X86.Sign.Inst
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlDsa.Round.Decompose
meta import VerifiedGarbage.Proof.MlDsa.Sample.ExpandMask
meta import VerifiedGarbage.Proof.MlDsa.Sample.Word
meta import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
meta import VerifiedGarbage.Proof.MlDsa.X86.Pack.HintBase
meta import VerifiedGarbage.Proof.MlDsa.X86.Sample.RejNtt
meta import VerifiedGarbage.Proof.MlDsa.X86.Sign.Local
meta import VerifiedGarbage.Proof.MlDsa.X86.Sign.PhaseK
meta import VerifiedGarbage.Proof.MlDsa.X86.Sign.PrimD
meta import VerifiedGarbage.Proof.MlDsa.X86.Sign.Words
meta import VerifiedGarbage.Proof.MlKem.X86.AddSub
meta import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal
meta import VerifiedGarbage.Proof.MlKem.X86.TopSeq

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa_expand_mask_poly`

The body is the SHAKE256 output of the seed at `scratch + 840`
(`sponge_piece`), then a branch on the public `γ₁` to the loop for its width
`c` (18 or 20), whose iteration `g` stores coefficients `4g` to `4g + 3`
(`coef_ok`): coefficient `i` reads the 32-bit word at byte `⌊ci/8⌋` of the
output, whose bits from `ci mod 8` on are those of the output from bit `ci` on
(`wordBits`: only its first 3 bytes matter), and stores `γ₁` minus their low
`c` bits modulo `q` (`subMask_eq`). Every address and branch depends only on
the pointers and `γ₁`: the taint analysis proves it constant time.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sample.ExpandMask

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86
open VG.Proof.MlDsa.X86.Sample
open VG.Proof.MlDsa.Sample
open VG.Impl.MlDsa.X86.Sample (argOp emCoef emBody emLoop qImm sponge)
open VG.Spec.MlDsa (Zq q H n ofInt)
open VG.Proof.MlDsa (coeffAt)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86.Sample (cR E1)
open VG.Proof.MlDsa.X86.Sample.RejNtt (nil_piece)

/-- The layout: `expandMask(seed, gamma1, a, scratch)`, 66 bytes of seed,
640 bytes of SHAKE256. -/
def L : Lay := { nA := 4, iA := 2, iS := 3, rate := 136, outlen := 640, mlen := some 66 }

theorem hL : L.Ok :=
  ⟨by decide, by decide, by decide, by decide, by decide, fun k hk => by cases hk; decide,
    ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩⟩

/-- `γ₁`. -/
abbrev γ (s₀ : State) : Nat := (arg s₀ 1).toNat

/-- The precondition. -/
def EPre (s₀ : State) : Prop := Pre L s₀ ∧ (γ s₀ = 2 ^ 17 ∨ γ s₀ = 2 ^ 19)

/-- The XOF output. -/
abbrev X (s₀ : State) : List Byte := L.out s₀

/-- The value stored for coefficient `i` of `c` bits of the output `X`. -/
abbrev emV (X : List Byte) (c i : Nat) : BitVec 32 :=
  zw (ofInt (((2 ^ (c - 1) : Nat) : Int) - (leNat X / 2 ^ (i * c) % 2 ^ c : Nat)))

/-- The widths of the coefficients. -/
def emOk (c : Nat) : Prop := c = 18 ∨ c = 20

/-! ## The loop -/

/-- Group `g`, with its first `k` coefficients stored. -/
structure GInv (c : Nat) (s₀ : State) (g k : Nat) (s : State) : Prop extends Base L s₀ s where
  out : ∀ p < 640, s.mem (L.sA s₀ + BitVec.ofNat 64 (840 + p)) = (X s₀).getD p 0
  esi : s.gpr .esi = L.sP s₀ + BitVec.ofNat 32 (840 + c / 2 * g)
  edi : s.gpr .edi = L.aP s₀ + BitVec.ofNat 32 (16 * g)
  ecx : s.gpr .ecx = BitVec.ofNat 32 (64 - g)
  coef : ∀ i < 4 * g + k, coeffAt s.mem (L.aA s₀) i = emV (X s₀) c i
  cγ : c = emC (γ s₀)

theorem emOk_le {c : Nat} (hc : emOk c) : c / 2 * 63 + c * 3 / 8 ≤ 637 := by rcases hc with rfl | rfl <;> decide

/-- Coefficient `4g + k`. -/
theorem coef_ok {c : Nat} (hc : emOk c) {s₀ : State} (hp : Pre L s₀) {g k : Nat} (hg : g < 64) (hk : k < 4)
    {s : State} (h : GInv c s₀ g k s) : WP isa (.block (emCoef c k)) s (GInv c s₀ g (k + 1)) := by
  have hs := hp.s_fit
  have ha := hp.a_fit
  have hle := emOk_le hc
  have hkk : c * k / 8 ≤ c * 3 / 8 := Nat.div_le_div_right (Nat.mul_le_mul_left c (by omega_arith))
  have hg' : c / 2 * g ≤ c / 2 * 63 := Nat.mul_le_mul_left _ (by omega_arith)
  have hc' : c ≤ 20 := by rcases hc with rfl | rfl <;> omega_arith
  have hsh : c * k % 8 + c ≤ 24 := by rcases hc with rfl | rfl <;> omega_arith
  -- the word read
  have eld : (L.sP s₀ + BitVec.ofNat 32 (840 + c / 2 * g) + BitVec.ofNat 32 (c * k / 8)).setWidth 64 =
      L.sA s₀ + BitVec.ofNat 64 (840 + (c / 2 * g + c * k / 8)) := by
    rw [ea_add (by simp only [L] at hs ⊢; omega_arith), Nat.add_assoc]
  have ild := hp.inS' h.wr (o := 840 + (c / 2 * g + c * k / 8)) (n := 4) (by omega_arith)
  -- the coefficient stored
  have est : (L.aP s₀ + BitVec.ofNat 32 (16 * g) + BitVec.ofNat 32 (4 * k)).setWidth 64 =
      coeffAddr (L.aA s₀) (4 * g + k) := by
    rw [ea_add (by simp only [L] at ha ⊢; omega_arith)]; congr 2; omega_arith
  have ist : InRegions s.wr (coeffAddr (L.aA s₀) (4 * g + k)) 4 := hp.inA h.wr (by omega_arith)
  -- its value
  generalize hw : s.mem.readW (L.sA s₀ + BitVec.ofNat 64 (840 + (c / 2 * g + c * k / 8))) 32 = w
  have hx : (w >>> (c * k % 8) &&& BitVec.ofNat 32 (2 ^ c - 1)).toNat =
      leNat (X s₀) / 2 ^ ((4 * g + k) * c) % 2 ^ c := by
    rw [BitVec.toNat_and, toNat_shr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ c - 1) (by
      have : 2 ^ c ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hc'; omega_arith), Nat.and_two_pow_sub_one_eq_mod,
      ← hw, wordBits s.mem _ (X s₀) (o := c / 2 * g + c * k / 8) hsh fun b hb => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
        exact h.out (c / 2 * g + c * k / 8 + b) (by omega_arith),
      show 8 * (c / 2 * g + c * k / 8) + c * k % 8 = (4 * g + k) * c by rcases hc with rfl | rfl <;> omega_arith]
  have e2 : (BitVec.ofNat 32 (2 ^ (c - 1))).toNat = 2 ^ (c - 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have : 2 ^ (c - 1) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega_arith); omega_arith)]
  have hv : BitVec.ofNat 32 (2 ^ (c - 1)) - (w >>> (c * k % 8) &&& BitVec.ofNat 32 (2 ^ c - 1)) +
      ((w >>> (c * k % 8) &&& BitVec.ofNat 32 (2 ^ c - 1)) - (w >>> (c * k % 8) &&& BitVec.ofNat 32 (2 ^ c - 1)) -
        (BitVec.ofBool (decide ((BitVec.ofNat 32 (2 ^ (c - 1))).toNat <
          (w >>> (c * k % 8) &&& BitVec.ofNat 32 (2 ^ c - 1)).toNat))).setWidth 32 &&& qImm) =
      emV (X s₀) c (4 * g + k) := by
    refine (subMask_eq (by rw [e2]; rcases hc with rfl | rfl <;> decide) (by
      rw [hx, e2]; have := Nat.mod_lt (leNat (X s₀) / 2 ^ ((4 * g + k) * c)) (Nat.two_pow_pos c)
      have : 2 ^ (c - 1) < q := by rcases hc with rfl | rfl <;> decide
      have : 2 ^ c = 2 * 2 ^ (c - 1) := by rcases hc with rfl | rfl <;> rfl
      omega_arith)).trans ?_
    rw [hx, e2]
  have fa : ∀ v : BitVec 32, Frame [L.aR s₀] s.mem (s.mem.writeW (coeffAddr (L.aA s₀) (4 * g + k)) v) :=
    fun v => (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (coeff_contains _ (by omega_arith))
  have fin : ∀ s' : State, s'.gpr .esp = s.gpr .esp → s'.gpr .esi = s.gpr .esi → s'.gpr .edi = s.gpr .edi →
      s'.gpr .ecx = s.gpr .ecx → s'.rd = s.rd → s'.wr = s.wr →
      s'.mem = s.mem.writeW (coeffAddr (L.aA s₀) (4 * g + k)) (emV (X s₀) c (4 * g + k)) →
      GInv c s₀ g (k + 1) s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7
    refine ⟨⟨by rw [e1, h.esp], by rw [e5, h.rd], by rw [e6, h.wr], ?_⟩, fun p hp' => ?_, by rw [e2, h.esi],
      by rw [e3, h.edi], by rw [e4, h.ecx], fun i hi => ?_, h.cγ⟩
    · rw [e7]; exact h.frame.writeW (r := L.aR s₀) (by simp) _ (coeff_contains _ (by omega_arith))
    · rw [e7]
      refine ((fa _) _ fun r hr hc => ?_).trans (h.out p hp')
      simp only [List.mem_singleton] at hr; subst hr
      exact hp.a_s _ hc ((hp.sub_s (o := 840 + p) (n := 1) (by omega_arith)) _ (Region.contains_self _ _))
    · rw [e7, coeffAt_writeW _ _ (by omega_arith) (by omega_arith)]
      by_cases e : 4 * g + k = i
      · rw [ifT e, ← e]
      · rw [ifF e]; exact h.coef i (by omega_arith)
  apply WP.of_runBlock
  by_cases hs0 : c * k % 8 = 0
  · rw [hs0, BitVec.ushiftRight_zero] at hv
    simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, emCoef, hs0, List.nil_append, List.cons_append,
      at_, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, State.ea, State.load32,
      State.store32, State.setReg, arithFlags, State.setFlags, Option.map_some, Option.bind_some, h.esi, h.edi,
      eld, ild, est, ist, hw, hv, Option.some.injEq, exists_eq_left']
    exact fin _ (by simp) (by simp) (by simp) (by simp) rfl rfl rfl
  · have h1 : 1 ≤ c * k % 8 := by omega_arith
    have h2 : c * k % 8 ≤ 31 := by omega_arith
    simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, emCoef, hs0, List.nil_append, List.cons_append,
      at_, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, execShift, readSrc, State.ea, State.load32,
      State.store32, State.setReg, arithFlags, State.setFlags, Option.map_some, Option.bind_some, h.esi, h.edi,
      eld, ild, est, ist, hw, hv, h1, h2, and_self, Option.some.injEq, exists_eq_left']
    exact fin _ (by simp) (by simp) (by simp) (by simp) rfl rfl rfl

/-- A group of 4 coefficients, and the pointers and counter advanced. -/
theorem body_ok {c : Nat} (hc : emOk c) {s₀ : State} (hp : Pre L s₀) {g : Nat} (hg : g < 64)
    {s : State} (h : GInv c s₀ g 0 s) :
    WP isa (.block (emBody c)) s fun s' => GInv c s₀ (g + 1) 0 s' ∧ eval .ne s' = some (decide (g + 1 < 64)) := by
  rw [emBody, show (List.range 4).flatMap (emCoef c) =
      emCoef c 0 ++ (emCoef c 1 ++ (emCoef c 2 ++ (emCoef c 3 ++ []))) from rfl, List.append_nil,
    List.append_assoc, WP.block_append_iff]
  refine (coef_ok hc hp hg (by omega_using []) h).mono fun s1 h1 => ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine (coef_ok hc hp hg (by omega_using []) h1).mono fun s2 h2 => ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine (coef_ok hc hp hg (by omega_using []) h2).mono fun s3 h3 => ?_
  rw [WP.block_append_iff]
  refine (coef_ok hc hp hg (by omega_using []) h3).mono fun h4s h4 => ?_
  apply WP.of_runBlock
  simp (config := {decide := true}) only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    State.setReg, arithFlags, State.setFlags, Option.bind_some, Option.some.injEq, exists_eq_left', ↓reduceIte]
  refine ⟨⟨⟨by simp [h4.esp], h4.rd, h4.wr, h4.frame⟩, h4.out, ?_, ?_, ?_,
    fun i (hi : i < 4 * (g + 1) + 0) => h4.coef i (by omega_using [hi]), h4.cγ⟩, ?_⟩
  · simp (config := {decide := true}) only [↓reduceIte, h4.esi]
    rw [add_ofNat_add, show 840 + c / 2 * g + c / 2 = 840 + c / 2 * (g + 1) by rw [Nat.mul_succ]; omega_using []]
  · simp (config := {decide := true}) only [↓reduceIte, h4.edi]
    rw [show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl, add_ofNat_add]; congr 2
  · simp (config := {decide := true}) only [↓reduceIte, h4.ecx]
    exact cnt_next hg
  · simp only [eval, h4.ecx]
    exact cnt_ne hg (by omega_using [])

theorem loop_piece {c : Nat} (hc : emOk c)
    (ht : TaintOk [.esi, .edi] (.block (emBody c))) :
    Piece EPre (PubP L) (fun s₀ s => GInv c s₀ 0 0 s) (fun s₀ s => GInv c s₀ 64 0 s)
      (.loop (.block (emBody c)) .ne) := by
  obtain ⟨_, ht⟩ := ht
  exact Piece.countLoop (by decide) (fun g s₀ s => GInv c s₀ g 0 s) [.esi, .edi]
    (fun g hg s₀ s hp h => body_ok hc hp.1 hg h)
    (fun g _ s₀ s₀' s s' _ _ hq h h' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h.esi, h'.esi, hq.sP hL]
      · rw [h.edi, h'.edi, hq.aP hL]) ht

/-- Before the branch on `γ₁`: `edi = a`, and whether `γ₁ = 2¹⁷` in ZF. -/
def Sel (s₀ s : State) : Prop :=
  Out L s₀ s ∧ s.gpr .edi = L.aP s₀ ∧ eval .e s = some (decide (γ s₀ = 2 ^ 17))

theorem sel_piece : Piece EPre (PubP L) (Out L) Sel
    (.block [.mov .edi (.mem (argOp 2)), .mov .eax (.mem (argOp 1)), .alu .cmp .eax (.imm 0x20000)]) := by
  refine Piece.taint [.esp] (fun s₀ s hp h => ?_) (fun s₀ s₀' s s' _ _ hq h h' r hr => ?_)
    (by native_taint_decide)
  · have a₁ := h.argEa (i := 1)
    have i₁ := h.argIn hp.1 (i := 1) (by decide)
    have v₁ := h.args 1 (by decide)
    have a₂ := h.argEa (i := 2)
    have i₂ := h.argIn hp.1 (i := 2) (by decide)
    have v₂ := h.args 2 (by decide)
    simp only [Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at a₁ a₂
    apply WP.of_runBlock
    simp only [reduceCtorEq, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, argOp, at_, runBlock_cons, runStep_some, runBlock_nil,
      exec, execAlu, readSrc, State.ea, State.load32, State.setReg, arithFlags, State.setFlags, Option.map_some,
      Option.bind_some, a₁, i₁, v₁, a₂, i₂, v₂, Option.some.injEq, exists_eq_left']
    refine ⟨⟨⟨⟨by simp [h.esp], h.rd, h.wr, h.frame⟩, h.args, by simp [h.esi]⟩, h.out⟩, by simp; rfl, ?_⟩
    simp only [eval, sub_beq_zero]
    rfl
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [h.esp, h'.esp, hq.e1]

theorem init_piece (c : Nat) (b : Bool) (hb : ∀ s₀, decide (γ s₀ = 2 ^ 17) = b → c = emC (γ s₀)) :
    Piece EPre (PubP L) (fun s₀ s => Sel s₀ s ∧ decide (γ s₀ = 2 ^ 17) = b) (fun s₀ s => GInv c s₀ 0 0 s)
    (.block [.alu .add .esi (.imm (BitVec.ofNat 32 840)), .mov .ecx (.imm 64)]) := by
  refine Piece.taint [] (fun s₀ s hp ⟨⟨h, hdi, _⟩, e⟩ => ?_) (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp))
    (by native_taint_decide)
  apply WP.of_runBlock
  simp only [Nat.reducePow, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    State.setReg, arithFlags, State.setFlags, Option.bind_some, Option.map_some, Option.some.injEq,
    exists_eq_left']
  exact ⟨⟨by simp [h.esp], h.rd, h.wr, h.frame⟩, h.out, by simp [h.esi], by simp [hdi], by simp,
    fun i hi => absurd hi (by omega_using []), hb s₀ e⟩

/-- The end: the polynomial of `ExpandMask` at `a`. -/
def Fin (s₀ s : State) : Prop :=
  Base L s₀ s ∧ Proof.MlDsa.PolyIs s.mem (L.aA s₀)
    (Spec.MlDsa.toRq (Spec.MlDsa.bitUnpack (H (L.Msg s₀) (32 * (1 + Spec.MlDsa.bitlen (γ s₀ - 1))))
      (γ s₀ - 1) (γ s₀)))

theorem fin_of {c : Nat} {s₀ s : State} (hγ : γ s₀ = 2 ^ 17 ∨ γ s₀ = 2 ^ 19) (hc : c = emC (γ s₀))
    (h : GInv c s₀ 64 0 s) : Fin s₀ s := by
  refine ⟨h.toBase, polyIs_of_coeffAt fun i hi => ?_⟩
  rw [expandMask_getElem _ hγ hi, h.coef i (by simp only [n] at hi; omega_using [hi]), emV, ← hc, (emC_eq hγ).2.2]
  have : X s₀ = H (L.Msg s₀) 640 := (H_eq _ _).symm
  rw [this, show 2 ^ (emC (γ s₀) - 1) = 2 ^ (c - 1) by rw [hc]]

theorem branch_piece : Piece EPre (PubP L) Sel Fin (.ite .e (emLoop 18) (emLoop 20)) := by
  refine Piece.ite (fun s₀ => decide (γ s₀ = 2 ^ 17)) (fun _ _ _ h => h.2.2)
    (fun s₀ s₀' _ _ hq => by rw [γ, γ, hq.2 1 (by decide)]) ?_ ?_
  · refine (Piece.seq (init_piece 18 true fun s₀ e => by rw [emC, ifT (of_decide_eq_true e)])
      (loop_piece (Or.inl rfl) ⟨_, by native_taint_decide⟩)).mono (fun _ _ _ h => h) fun s₀ s hp h => ?_
    exact fin_of hp.2 h.cγ h
  · refine (Piece.seq (init_piece 20 false fun s₀ e => by rw [emC, ifF (of_decide_eq_false e)])
      (loop_piece (Or.inr rfl) ⟨_, by native_taint_decide⟩)).mono (fun _ _ _ h => h) fun s₀ s hp h => ?_
    exact fin_of hp.2 h.cγ h

end VG.Proof.MlDsa.X86.Sample.ExpandMask

namespace VG.Proof.MlDsa.X86.Sample.ExpandMask

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86
open VG.Proof.MlDsa.X86.Sample
open VG.Impl.MlDsa.X86.Sample (argOp emLoop sponge)

/-! ## The whole function -/

theorem main_piece : Piece EPre (PubP L) (fun s₀ s => s = P0 s₀) Fin
    (.seq (sponge 3 136 (.imm 66) 640)
      (.seq (.block [.mov .edi (.mem (argOp 2)), .mov .eax (.mem (argOp 1)), .alu .cmp .eax (.imm 0x20000)])
        (.ite .e (emLoop 18) (emLoop 20)))) :=
  Piece.seq ((sponge_piece hL).pre_mono (fun _ h => h.1) fun _ _ _ _ h => h) <|
    Piece.seq sel_piece branch_piece

theorem piece : Piece EPre (PubP L) (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (Fin s₀) s₀ s')
    Impl.MlDsa.X86.Sample.expandMask :=
  Piece.leaf L.W (NoSp.of_all (by decide +kernel))
    (fun _ hp => ⟨by have := hp.1.sp; omega_using [this], by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1)
    (main_piece.mono (fun _ _ _ h => h) fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h⟩)

theorem EPre.of {s₀ : State} (h : (Proof.MlDsa.expandMaskContract X86.abi 56).pre s₀) : EPre s₀ := by
  sig_pre [Proof.MlDsa.expandMaskContract, Proof.MlDsa.expandMaskSig, X86.abi, X86.argSlots, X86.argVal,
    X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    show (66 : Nat) < 136 by decide⟩, h22⟩

/-- Memory with the arguments `0`, `2¹⁷`, `0x100` and `0x1000` at `0x5004`. -/
def satMem : Mem := fun a => if a = 0x500a then 2 else if a = 0x500d then 1 else if a = 0x5011 then 0x10 else 0

theorem verified :
    Verified X86.target Impl.MlDsa.X86.Sample.expandMask (Proof.MlDsa.expandMaskContract X86.abi 56) := by
  refine Piece.verified ((piece.pre_mono (fun _ h => EPre.of h) fun s s' _ _ h => ?_).mono
    (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · sig_pub [Proof.MlDsa.expandMaskContract, Proof.MlDsa.expandMaskSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at h
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := h
    refine ⟨e₁, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => exact e₂
    | 1, _ => exact e₃
    | 2, _ => exact e₄
    | 3, _ => exact e₅
  · obtain ⟨habi, -, -, s, ⟨-, hf⟩, hm, -⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [Proof.MlDsa.expandMaskContract, Proof.MlDsa.expandMaskSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    exact Proof.MlDsa.Arith.polyIs_frame hm (fun r hr => by rw [List.mem_singleton.mp hr]; exact ((EPre.of h₀).1.hW _ List.mem_cons_self).1.symm) hf
  · let st := satState satMem [⟨0, 66⟩] [⟨0x100, 1024⟩, ⟨0x1000, 2048⟩, ⟨0x5004, 16⟩]
    refine ⟨st, ?_⟩
    sig_sat_check [Proof.MlDsa.expandMaskContract, Proof.MlDsa.expandMaskSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]

end VG.Proof.MlDsa.X86.Sample.ExpandMask

end

/-! ### `MlDsa.X86.Sign.Inst`, which this module and modules that import it used -/

section

/-! ### `MlDsa.X86.Pack.HintPack`, which only this module used -/

section

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa_hint_bit_pack`

The code follows the fold form of `HintBitPack` (`Pack/Hint.lean`, `hpS` and
`hpT` of `Pack/Hint2.lean`) step by step: the bytes of `y` are the array of
the spec, and `eax` its index, which stays below `ω` because it counts the 1s
before the current coefficient (`hpT_idx_lt`).

Constant time but for the hint: the invariants state every register the
code branches on or addresses memory with as a function of the entry state
`s₀`, through the hint, which two runs with the same public data and leak
agree on (`PPub`); so the branches (`Piece.ite`) and the addresses (the
taint analysis, `Piece.taint`) agree.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Pack.Hint

open VG VG.X86 VG.Impl.MlDsa.X86.Pack
open VG.Impl.MlKem.X86 (at_ saveRegs)
open VG.Proof.MlKem.X86
open VG.Spec.MlDsa VG.Proof.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem (bytesAt_writeW8 bytesAt_eq)
open VG.Proof.MlDsa.Pack

namespace Pk

section
variable (s₀ : State)
/-- `hlen`, `len`, `k`. -/
abbrev hL : Nat := (arg s₀ 1).toNat
abbrev yL : Nat := (arg s₀ 4).toNat
abbrev K : Nat := yL s₀ - ω s₀
/-- `y`. -/
abbrev yR : Region := ⟨wA s₀, yL s₀⟩
/-- The hint. -/
abbrev H : List (Vector Bool n) := hintAt s₀.mem (rA s₀) (K s₀)
/-- The spec's state after `i` polynomials, and `j` coefficients. -/
abbrev S (i : Nat) : Array Byte × Nat := hpS (ω s₀) (K s₀) (H s₀) i
abbrev T (i j : Nat) : Array Byte × Nat := hpT (ω s₀) (K s₀) (H s₀) i j
/-- Coefficient `j` of polynomial `i`. -/
abbrev bit (i j : Nat) : Bool := ((H s₀).getD i noHint)[j]!
end

structure Pre (s₀ : State) : Prop extends Lay s₀ (hL s₀ * 4) (yL s₀) where
  par : (ω s₀, K s₀) ∈ hintParams
  le : ω s₀ ≤ yL s₀
  hlen : hL s₀ = 256 * K s₀
  ones : hintOnes (H s₀) ≤ ω s₀

theorem Pre.of {s₀ : State} (h : (hintBitPackContract X86.abi 16).pre s₀) : Pre s₀ := by
  sig_pre [hintBitPackContract, hintBitPackSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, h16, h17, h18, h19⟩

theorem Pre.facts {s₀ : State} (hp : Pre s₀) :
    4 ≤ K s₀ ∧ K s₀ ≤ 8 ∧ ω s₀ ≤ 80 ∧ ω s₀ + K s₀ = yL s₀ ∧ hL s₀ = 256 * K s₀ := by
  have := mem_hintParams hp.par
  have := hp.le
  have := hp.hlen
  have e : K s₀ = yL s₀ - ω s₀ := rfl
  omega_arith

/-- The public data: `esp`, the arguments and the hint. -/
structure Pub (s₀ s₀' : State) : Prop where
  e0 : E0 s₀ = E0 s₀'
  a0 : arg s₀ 0 = arg s₀' 0
  a1 : arg s₀ 1 = arg s₀' 1
  a2 : arg s₀ 2 = arg s₀' 2
  a3 : arg s₀ 3 = arg s₀' 3
  a4 : arg s₀ 4 = arg s₀' 4
  h : H s₀ = H s₀'

theorem Pub.of {s₀ s₀' : State} (hp : Pre s₀) (h : (hintBitPackContract X86.abi 16).pub s₀ s₀') : Pub s₀ s₀' := by
  sig_pub [hintBitPackContract, hintBitPackSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e, hl, a0, a1, a2, a3, a4⟩ := h
  refine ⟨e, a0, a1, a2, a3, a4, ?_⟩
  rw [← a0, ← a1] at hl
  have hw := coeffAt_of_leak hl
  simp only [H, K, yL, ω, rA, ← a0, ← a2, ← a4]
  exact hintAt_congr fun t ht => hw t (by have := hp.hlen; simp only [hL, K, yL, ω] at this; omega_arith)

theorem Pub.eK {s₀ s₀' : State} (h : Pub s₀ s₀') : K s₀ = K s₀' := by
  show (arg s₀ 4).toNat - (arg s₀ 2).toNat = (arg s₀' 4).toNat - (arg s₀' 2).toNat; rw [h.a2, h.a4]
theorem Pub.eω {s₀ s₀' : State} (h : Pub s₀ s₀') : ω s₀ = ω s₀' := by
  show (arg s₀ 2).toNat = (arg s₀' 2).toNat; rw [h.a2]
theorem Pub.eT {s₀ s₀' : State} (h : Pub s₀ s₀') (i j : Nat) : T s₀ i j = T s₀' i j := by
  show hpT (ω s₀) (K s₀) (H s₀) i j = hpT (ω s₀') (K s₀') (H s₀') i j; rw [h.h, h.eω, h.eK]
/-! ## What holds throughout the body -/

structure Base (s₀ s : State) : Prop where
  esp : s.gpr .esp = (P0 s₀).gpr .esp
  rd : s.rd = (P0 s₀).rd
  wr : s.wr = (P0 s₀).wr
  frame : Frame [yR s₀] (P0 s₀).mem s.mem

theorem Base.keep {s₀ s s' : State} (h : Base s₀ s) {rs : List Reg} (k : Keep rs s s') (hsp : Reg.esp ∉ rs)
    (hm : Frame [yR s₀] s.mem s'.mem) : Base s₀ s' :=
  ⟨(k.gpr hsp).trans h.esp, k.2.1.trans h.rd, k.2.2.trans h.wr, h.frame.trans hm⟩

namespace Base
variable {s₀ s : State} (hp : Pre s₀) (h : Base s₀ s)
include hp h

theorem argw {i : Nat} (hi : i < 5) : s.mem.readW (argAddr s₀ i) 32 = arg s₀ i := by
  rw [h.frame.readW (arg_contains (n := 5) hi hp.sp') (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hp.w_g.symm) (by decide)]
  exact hp.P0_argw hi

theorem argIn {i : Nat} (hi : i < 5) : InRegions (s.rd ++ s.wr) (argAddr s₀ i) 4 := hp.argIn h.rd h.wr hi

/-- A word of the hint, as on entry. -/
theorem word {t : Nat} (ht : t < 256 * K s₀) : coeffAt s.mem (rA s₀) t = coeffAt s₀.mem (rA s₀) t := by
  have := hp.facts
  have hf := hp.r_fit
  have hc : (⟨rA s₀, hL s₀ * 4⟩ : Region).Contains (coeffAddr (rA s₀) t) 4 :=
    Offset.contains_base _ (by omega_arith) (by omega_arith)
  rw [coeffAt_eq, coeffAt_eq, h.frame.readW hc (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hp.r_w) (by decide),
    hp.P0_keep.readW hc (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [← hp.stk_eq]; exact hp.stk_r.symm) (by decide)]

theorem inH {t : Nat} (ht : t < 256 * K s₀) : InRegions (s.rd ++ s.wr) (coeffAddr (rA s₀) t) 4 := by
  have := hp.facts
  have hf := hp.r_fit
  rw [h.rd, h.wr, pushed_rd, hp.rd]
  exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩

theorem inY {t : Nat} (ht : t < yL s₀) : InRegions s.wr (wA s₀ + BitVec.ofNat 64 t) 1 := by
  have hf := hp.w_fit
  rw [h.wr, P0_wr, hp.wr]
  exact ⟨yR s₀, by simp, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩

end Base

/-- A byte of `y`. -/
theorem yAddr {s₀ : State} (hp : Pre s₀) {t : Nat} (ht : t < yL s₀) :
    addr (arg s₀ 3 + BitVec.ofNat 32 t) 0 = wA s₀ + BitVec.ofNat 64 t := by
  have := hp.w_fit; rw [addr_add (by omega_arith), Nat.add_zero]

/-- A word of the hint. -/
theorem hAddr {s₀ : State} (hp : Pre s₀) {t : Nat} (ht : t < 256 * K s₀) :
    addr (arg s₀ 0 + BitVec.ofNat 32 (4 * t)) 0 = coeffAddr (rA s₀) t := by
  have := hp.facts; have := hp.r_fit; rw [addr_add (by omega_arith), Nat.add_zero]

theorem bit_eq {s₀ : State} {i j : Nat} (hi : i < K s₀) (hj : j < 256) :
    bit s₀ i j = decide (coeffAt s₀.mem (rA s₀) (256 * i + j) ≠ 0) := hintAt_get hi hj

/-! ## Zeroing `y` -/

/-- After `t` bytes. -/
structure ZI (s₀ : State) (t : Nat) (s : State) : Prop extends Base s₀ s where
  edi : s.gpr .edi = arg s₀ 3 + BitVec.ofNat 32 t
  ecx : s.gpr .ecx = BitVec.ofNat 32 (yL s₀ - t)
  eax : s.gpr .eax = 0
  zero : ∀ u < t, s.mem (wA s₀ + BitVec.ofNat 64 u) = 0

theorem zinit_piece : Piece Pre Pub (fun s₀ s => s = P0 s₀) (ZI · 0) (.block hbpZeroInit) := by
  refine Piece.taint [.esp] (fun s₀ s hp e => ?_) (fun s₀ s₀' s s' _ _ hq e e' r hr => ?_) (by native_taint_decide)
  · subst e
    have b₀ : Base s₀ (P0 s₀) := ⟨rfl, rfl, rfl, Frame.refl _ _⟩
    have a3 : addr ((P0 s₀).gpr .esp) 32 = argAddr s₀ 3 := argEa rfl 3
    have a4 : addr ((P0 s₀).gpr .esp) 36 = argAddr s₀ 4 := argEa rfl 4
    have i3 := b₀.argIn hp (i := 3) (by omega_arith)
    have i4 := b₀.argIn hp (i := 4) (by omega_arith)
    have v3 := b₀.argw hp (i := 3) (by omega_arith)
    have v4 := b₀.argw hp (i := 4) (by omega_arith)
    have hb : WP isa (.block hbpZeroInit) (P0 s₀) fun s' => s'.gpr .edi = arg s₀ 3 ∧ s'.gpr .ecx = arg s₀ 4 ∧
        s'.gpr .eax = 0 ∧ s'.mem = (P0 s₀).mem := by
      hrun [hbpZeroInit, a3, a4, i3, i4, v3, v4]
    refine (WP.keep [.edi, .ecx, .eax] hb (by decide)).mono fun s' ⟨⟨e1, e2, e3, m⟩, k⟩ =>
      ⟨b₀.keep k (by decide) (by rw [m]; exact Frame.refl _ _), by rw [e1]; simp, by rw [e2]; simp, e3,
        fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [e, e', P0_esp, P0_esp, hq.e0]

theorem zstep {s₀ : State} (hp : Pre s₀) {t : Nat} (ht : t < yL s₀) {s : State} (h : ZI s₀ t s) :
    WP isa (.block hbpZeroBody) s fun s' => ZI s₀ (t + 1) s' ∧ isa.eval .ne s' = some (decide (t + 1 < yL s₀)) := by
  have hf := hp.w_fit
  have := hp.facts
  have ea := yAddr hp ht
  have hin := h.inY hp ht
  have hb : WP isa (.block hbpZeroBody) s fun s' => s'.gpr .edi = s.gpr .edi + 1 ∧ s'.gpr .ecx = s.gpr .ecx - 1 ∧
      s'.zf = some (s.gpr .ecx - 1 == 0) ∧
      s'.mem = s.mem.writeW (wA s₀ + BitVec.ofNat 64 t) (BitVec.setWidth 8 (0 : BitVec 32)) := by
    hrun [hbpZeroBody, h.edi, ea, hin, h.eax]
  have hc : (yR s₀).Contains (wA s₀ + BitVec.ofNat 64 t) (8 / 8) := Offset.contains_base _ (by omega_arith) (by omega_arith)
  refine (WP.keep [.edi, .ecx] hb (by decide)).mono fun s' ⟨⟨e1, e2, z, m⟩, k⟩ => ?_
  have hm : Frame [yR s₀] s.mem s'.mem := by
    rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ hc
  refine ⟨⟨h.keep k (by decide) hm, by rw [e1, h.edi, add_one'], by rw [e2, h.ecx]; exact cnt_next ht,
      by rw [k.gpr (by decide), h.eax], fun u hu => ?_⟩, eval_ne_cnt ht (by omega_arith) (by rw [z, h.ecx])⟩
  rw [m, VG.WriteBytes.writeW8_apply]
  split
  · rfl
  · rename_i hne
    exact h.zero u (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) fun e => hne (by rw [e]))

theorem zloop_piece : Piece Pre Pub (ZI · 0) (fun s₀ s => ZI s₀ (yL s₀) s) (.loop (.block hbpZeroBody) .ne) :=
  countLoopN (fun t s₀ s => ZI s₀ t s) yL (fun s₀ hp => by have := hp.facts; omega_arith)
    (fun _ _ _ _ hq => by simp only [yL, hq.a4]) [.edi] (fun t s₀ s hp h ht => zstep hp ht h)
    (fun t s₀ s₀' s s' _ _ hq h h' r hr => by
      simp only [List.mem_singleton] at hr
      subst hr
      rw [h.edi, h'.edi, hq.a3]) (by native_taint_decide)

/-! ## The polynomials -/

/-- Within polynomial `i`: the registers of coefficient `j`, and the data
after `d` coefficients. -/
structure CI (s₀ : State) (i j d : Nat) (s : State) : Prop extends Base s₀ s where
  lt : i < K s₀
  esi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (4 * (256 * i + j))
  ebx : s.gpr .ebx = BitVec.ofNat 32 j
  eax : s.gpr .eax = BitVec.ofNat 32 (T s₀ i d).2
  ecx : s.gpr .ecx = arg s₀ 3 + BitVec.ofNat 32 (ω s₀ + i)
  edi : s.gpr .edi = BitVec.ofNat 32 (K s₀ - i)
  y : bytesAt s.mem (wA s₀) (yL s₀) = (T s₀ i d).1.toList

/-- `CI`, after a block that writes only `edx` and the flags. -/
theorem CI.edx {s₀ s s' : State} {i j d : Nat} (h : CI s₀ i j d s) (k : Keep [.edx] s s') (hm : s'.mem = s.mem) :
    CI s₀ i j d s' :=
  ⟨h.keep k (by decide) (by rw [hm]; exact Frame.refl _ _), h.lt, by rw [k.gpr (by decide), h.esi],
    by rw [k.gpr (by decide), h.ebx], by rw [k.gpr (by decide), h.eax], by rw [k.gpr (by decide), h.ecx], by rw [k.gpr (by decide), h.edi], by rw [hm, h.y]⟩

/-- Before polynomial `i`. -/
structure PI (s₀ : State) (i : Nat) (s : State) : Prop extends Base s₀ s where
  esi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (4 * (256 * i))
  eax : s.gpr .eax = BitVec.ofNat 32 (S s₀ i).2
  ecx : s.gpr .ecx = arg s₀ 3 + BitVec.ofNat 32 (ω s₀ + i)
  edi : s.gpr .edi = BitVec.ofNat 32 (K s₀ - i)
  y : bytesAt s.mem (wA s₀) (yL s₀) = (S s₀ i).1.toList

theorem setup_piece : Piece Pre Pub (fun s₀ s => ZI s₀ (yL s₀) s) (PI · 0) (.block hbpSetup) := by
  refine Piece.taint [.esp] (fun s₀ s hp h => ?_) (fun s₀ s₀' s s' _ _ hq h h' r hr => ?_) (by native_taint_decide)
  · have a0 : addr (s.gpr .esp) 20 = argAddr s₀ 0 := argEa h.esp 0
    have a2 : addr (s.gpr .esp) 28 = argAddr s₀ 2 := argEa h.esp 2
    have a3 : addr (s.gpr .esp) 32 = argAddr s₀ 3 := argEa h.esp 3
    have a4 : addr (s.gpr .esp) 36 = argAddr s₀ 4 := argEa h.esp 4
    have i0 := h.argIn hp (i := 0) (by omega_arith)
    have i2 := h.argIn hp (i := 2) (by omega_arith)
    have i3 := h.argIn hp (i := 3) (by omega_arith)
    have i4 := h.argIn hp (i := 4) (by omega_arith)
    have v0 := h.argw hp (i := 0) (by omega_arith)
    have v2 := h.argw hp (i := 2) (by omega_arith)
    have v3 := h.argw hp (i := 3) (by omega_arith)
    have v4 := h.argw hp (i := 4) (by omega_arith)
    have hb : WP isa (.block hbpSetup) s fun s' => s'.gpr .esi = arg s₀ 0 ∧
        s'.gpr .ecx = arg s₀ 3 + arg s₀ 2 ∧ s'.gpr .edi = arg s₀ 4 - arg s₀ 2 ∧ s'.mem = s.mem := by
      hrun [hbpSetup, a0, a2, a3, a4, i0, i2, i3, i4, v0, v2, v3, v4]
    have hf := hp.facts
    have l2 := (arg s₀ 2).isLt
    have l4 := (arg s₀ 4).isLt
    refine (WP.keep [.esi, .ecx, .edi] hb (by decide)).mono fun s' ⟨⟨e0, ec, eb, m⟩, k⟩ =>
      ⟨h.keep k (by decide) (by rw [m]; exact Frame.refl _ _), by rw [e0]; simp, ?_, ?_, ?_, ?_⟩
    · rw [k.gpr (by decide), h.eax]; rfl
    · rw [ec]; simp
    · rw [eb]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      simp only [K, yL, ω] at hf ⊢
      omega_arith
    · rw [m]
      refine bytesAt_eq (by simp [S, hpS_zero]; omega_arith) fun u hu => ?_
      rw [h.zero u hu]
      simp [S, hpS_zero]
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [h.esp, h'.esp, P0_esp, P0_esp, hq.e0]

theorem b0_piece (i : Nat) : Piece Pre Pub (fun s₀ s => PI s₀ i s ∧ i < K s₀) (fun s₀ s => CI s₀ i 0 0 s)
    (.block [.mov .ebx (.imm 0)]) := by
  refine Piece.taint [] (fun s₀ s hp ⟨h, hi⟩ => ?_) (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp))
    (by native_taint_decide)
  have hb : WP isa (.block [.mov .ebx (.imm 0)]) s fun s' => s'.gpr .ebx = 0 ∧ s'.mem = s.mem := by hrun
  exact (WP.keep [.ebx] hb (by decide)).mono fun s' ⟨⟨e, m⟩, k⟩ =>
    ⟨h.keep k (by decide) (by rw [m]; exact Frame.refl _ _), hi, by rw [k.gpr (by decide), h.esi]; rfl, by rw [e]; rfl,
      by rw [k.gpr (by decide), h.eax, T, hpT_zero], by rw [k.gpr (by decide), h.ecx],
      by rw [k.gpr (by decide), h.edi], by rw [m, h.y, T, hpT_zero]⟩

theorem ne_zero_eq (v : BitVec 32) : (!(v == 0)) = decide (v ≠ 0) := by
  by_cases hv : v = 0 <;> simp [hv, Bool.beq_eq_decide_eq]

theorem load_piece (i j : Nat) : Piece Pre Pub (fun s₀ s => CI s₀ i j j s ∧ j < 256)
    (fun s₀ s => (CI s₀ i j j s ∧ j < 256) ∧ isa.eval .ne s = some (bit s₀ i j)) (.block hbpLoad) := by
  refine Piece.taint [.esi] (fun s₀ s hp ⟨h, hj⟩ => ?_) (fun s₀ s₀' s s' _ _ hq ⟨h, _⟩ ⟨h', _⟩ r hr => ?_)
    (by native_taint_decide)
  · have hf := hp.facts
    have ht : 256 * i + j < 256 * K s₀ := by have := h.lt; omega_arith
    have ea : addr (s.gpr .esi) 0 = coeffAddr (rA s₀) (256 * i + j) := by rw [h.esi]; exact hAddr hp ht
    have hin := h.inH hp ht
    have hb : WP isa (.block hbpLoad) s fun s' =>
        s'.zf = some (s.mem.readW (coeffAddr (rA s₀) (256 * i + j)) 32 == 0) ∧ s'.mem = s.mem := by
      hrun [hbpLoad, ea, hin]
    refine (WP.keep [.edx] hb (by decide)).mono fun s' ⟨⟨z, m⟩, k⟩ => ⟨⟨h.edx k m, hj⟩, ?_⟩
    show s'.zf.map (!·) = _
    rw [z, ← coeffAt_eq, h.word hp ht, bit_eq h.lt hj]
    simp only [Option.map_some, ne_zero_eq]
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [h.esi, h'.esi, hq.a0]

theorem y_piece (i j : Nat) : Piece Pre Pub (fun s₀ s => ((CI s₀ i j j s ∧ j < 256) ∧
      isa.eval .ne s = some (bit s₀ i j)) ∧ bit s₀ i j = true)
    (fun s₀ s => (CI s₀ i j j s ∧ j < 256 ∧ bit s₀ i j = true) ∧ s.gpr .edx = arg s₀ 3) (.block hbpY) := by
  refine Piece.taint [.esp] (fun s₀ s hp ⟨⟨⟨h, hj⟩, _⟩, h1⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hq ⟨⟨⟨h, _⟩, _⟩, _⟩ ⟨⟨⟨h', _⟩, _⟩, _⟩ r hr => ?_) (by native_taint_decide)
  · have a3 : addr (s.gpr .esp) 32 = argAddr s₀ 3 := argEa h.esp 3
    have i3 := h.argIn hp (i := 3) (by omega_arith)
    have v3 := h.argw hp (i := 3) (by omega_arith)
    have hb : WP isa (.block hbpY) s fun s' => s'.gpr .edx = arg s₀ 3 ∧ s'.mem = s.mem := by
      hrun [hbpY, a3, i3, v3]
    exact (WP.keep [.edx] hb (by decide)).mono fun s' ⟨⟨e, m⟩, k⟩ => ⟨⟨h.edx k m, hj, h1⟩, e⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [h.esp, h'.esp, P0_esp, P0_esp, hq.e0]

theorem set_piece (i j : Nat) : Piece Pre Pub (fun s₀ s => (CI s₀ i j j s ∧ j < 256 ∧ bit s₀ i j = true) ∧
      s.gpr .edx = arg s₀ 3) (fun s₀ s => CI s₀ i j (j + 1) s ∧ j < 256)
    (.block hbpSet) := by
  refine Piece.taint [.edx, .eax] (fun s₀ s hp ⟨⟨h, hj, h1⟩, hy⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hq ⟨⟨h, _⟩, hy⟩ ⟨⟨h', _⟩, hy'⟩ r hr => ?_) (by native_taint_decide)
  · have hf := hp.facts
    have hw := hp.w_fit
    have hlt : (T s₀ i j).2 < ω s₀ :=
      hpT_idx_lt (hintAt_length _ _ _) hp.ones h.lt (show j < n from hj) h1
    have ea : addr (s.gpr .edx + s.gpr .eax) 0 = wA s₀ + BitVec.ofNat 64 (T s₀ i j).2 := by
      rw [hy, h.eax]; exact yAddr hp (by omega_arith)
    have hin := h.inY hp (t := (T s₀ i j).2) (by omega_arith)
    have hb : WP isa (.block hbpSet) s fun s' => s'.gpr .eax = s.gpr .eax + 1 ∧
        s'.mem = s.mem.writeW (wA s₀ + BitVec.ofNat 64 (T s₀ i j).2) (BitVec.setWidth 8 (s.gpr .ebx)) := by
      hrun [hbpSet, ea, hin]
    have hT : T s₀ i (j + 1) = ((T s₀ i j).1.set! (T s₀ i j).2 (BitVec.ofNat 8 j), (T s₀ i j).2 + 1) := by
      show hpT _ _ _ i (j + 1) = _
      have h1' : ((H s₀).getD i noHint)[j]! = true := h1
      rw [hpT_succ, hpStep, h1']; rfl
    refine (WP.keep [.edx, .eax] hb (by decide)).mono fun s' ⟨⟨ea', m⟩, k⟩ => ⟨⟨h.keep k (by decide) ?_, h.lt,
      by rw [k.gpr (by decide), h.esi], by rw [k.gpr (by decide), h.ebx], ?_, by rw [k.gpr (by decide), h.ecx], by rw [k.gpr (by decide), h.edi], ?_⟩, hj⟩
    · rw [m]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    · rw [ea', h.eax, hT, ofNat_add_one]
    · rw [m, bytesAt_writeW8 _ _ (by omega_arith) (by omega_arith), h.y, hT, h.ebx, b8_eq, toNat_ofNat32 (by omega_arith),
        Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hy, hy', hq.a3]
    · rw [h.eax, h'.eax, hq.eT]

theorem skip_piece (i j : Nat) : Piece Pre Pub (fun s₀ s => ((CI s₀ i j j s ∧ j < 256) ∧
      isa.eval .ne s = some (bit s₀ i j)) ∧ bit s₀ i j = false) (fun s₀ s => CI s₀ i j (j + 1) s ∧ j < 256)
    (.block []) :=
  nil_piece fun s₀ s _ ⟨⟨⟨h, hj⟩, _⟩, h0⟩ => by
    have hT : T s₀ i (j + 1) = T s₀ i j := by
      show hpT _ _ _ i (j + 1) = _
      have h0' : ((H s₀).getD i noHint)[j]! = false := h0
      rw [hpT_succ, hpStep, h0']; rfl
    exact ⟨⟨h.toBase, h.lt, h.esi, h.ebx, by rw [hT]; exact h.eax, h.ecx, h.edi, by rw [hT]; exact h.y⟩, hj⟩

theorem cmp256 {j : Nat} (hj : j < 256) :
    (BitVec.ofNat 32 (j + 1) - 256 == 0) = decide (j + 1 = 256) := by
  rw [sub_beq_zero, toNat_ofNat32 (by omega_arith)]; rfl

theorem next_piece (i j : Nat) : Piece Pre Pub (fun s₀ s => CI s₀ i j (j + 1) s ∧ j < 256)
    (fun s₀ s => CI s₀ i (j + 1) (j + 1) s ∧ isa.eval .ne s = some (decide (j + 1 < 256))) (.block hbpNext) := by
  refine Piece.taint [] (fun s₀ s hp ⟨h, hj⟩ => ?_) (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp))
    (by native_taint_decide)
  have hb : WP isa (.block hbpNext) s fun s' => s'.gpr .esi = s.gpr .esi + 4 ∧ s'.gpr .ebx = s.gpr .ebx + 1 ∧
      s'.zf = some (s.gpr .ebx + 1 - 256 == 0) ∧ s'.mem = s.mem := by hrun [hbpNext]
  refine (WP.keep [.esi, .ebx] hb (by decide)).mono fun s' ⟨⟨e1, e2, z, m⟩, k⟩ =>
    ⟨⟨h.keep k (by decide) (by rw [m]; exact Frame.refl _ _), h.lt, ?_, by rw [e2, h.ebx, ofNat_add_one],
      by rw [k.gpr (by decide), h.eax], by rw [k.gpr (by decide), h.ecx],
      by rw [k.gpr (by decide), h.edi], by rw [m, h.y]⟩, ?_⟩
  · rw [e1, h.esi, add_four']; congr 2
  · show s'.zf.map (!·) = _
    rw [z, h.ebx, ofNat_add_one, cmp256 hj]
    by_cases e : j + 1 = 256
    · simp [e]
    · simp only [e, decide_false, Option.map_some, Bool.not_false, Option.some.injEq]
      exact (decide_eq_true (by omega_arith)).symm

theorem coef_piece (i j : Nat) : Piece Pre Pub (fun s₀ s => CI s₀ i j j s ∧ j < 256)
    (fun s₀ s => CI s₀ i (j + 1) (j + 1) s ∧ isa.eval .ne s = some (decide (j + 1 < 256))) hbpCoef :=
  Piece.seq (load_piece i j) <| Piece.seq (Piece.ite (fun s₀ => bit s₀ i j) (fun _ _ _ h => h.2)
    (fun s₀ s₀' _ _ hq => by show ((H s₀).getD i noHint)[j]! = ((H s₀').getD i noHint)[j]!; rw [hq.h])
    (Piece.seq (y_piece i j) (set_piece i j)) (skip_piece i j)) (next_piece i j)

theorem end_piece (i : Nat) : Piece Pre Pub (fun s₀ s => CI s₀ i 256 256 s)
    (fun s₀ s => PI s₀ (i + 1) s ∧ isa.eval .ne s = some (decide (i + 1 < K s₀))) (.block hbpEnd) := by
  refine Piece.taint [.ecx] (fun s₀ s hp h => ?_) (fun s₀ s₀' s s' _ _ hq h h' r hr => ?_) (by native_taint_decide)
  · have hf := hp.facts
    have hw := hp.w_fit
    have hi := h.lt
    have ea : addr (s.gpr .ecx) 0 = wA s₀ + BitVec.ofNat 64 (ω s₀ + i) := by rw [h.ecx]; exact yAddr hp (by omega_arith)
    have hin := h.inY hp (t := ω s₀ + i) (by omega_arith)
    have hb : WP isa (.block hbpEnd) s fun s' => s'.gpr .ecx = s.gpr .ecx + 1 ∧ s'.gpr .edi = s.gpr .edi - 1 ∧
        s'.zf = some (s.gpr .edi - 1 == 0) ∧
        s'.mem = s.mem.writeW (wA s₀ + BitVec.ofNat 64 (ω s₀ + i)) (BitVec.setWidth 8 (s.gpr .eax)) := by
      hrun [hbpEnd, ea, hin]
    have hle : (T s₀ i 256).2 ≤ ω s₀ := hpT_idx_le (hintAt_length _ _ _) hp.ones hi
    have hS : S s₀ (i + 1) = ((T s₀ i n).1.set! (ω s₀ + i) (BitVec.ofNat 8 (T s₀ i n).2), (T s₀ i n).2) :=
      hpS_succ _ _ _ i
    refine (WP.keep [.ecx, .edi] hb (by decide)).mono fun s' ⟨⟨e1, e2, z, m⟩, k⟩ =>
      ⟨⟨h.keep k (by decide) ?_, ?_, ?_, ?_, ?_, ?_⟩,
        eval_ne_cnt hi (by omega_arith) (by rw [z, h.edi])⟩
    · rw [m]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    · rw [k.gpr (by decide), h.esi]; congr 2
    · rw [k.gpr (by decide), h.eax, hS]
    · rw [e1, h.ecx, add_one']; rfl
    · rw [e2, h.edi]; exact cnt_next hi
    · rw [m, bytesAt_writeW8 _ _ (by omega_arith) (by omega_arith), h.y, hS, h.eax, b8_eq, toNat_ofNat32 (by omega_arith),
        Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [h.ecx, h'.ecx, hq.a3, hq.eω]

theorem poly_piece (i : Nat) : Piece Pre Pub (fun s₀ s => PI s₀ i s ∧ i < K s₀)
    (fun s₀ s => PI s₀ (i + 1) s ∧ isa.eval .ne s = some (decide (i + 1 < K s₀))) hbpPoly :=
  Piece.seq (b0_piece i) <| Piece.seq (loopN (fun j s₀ s => CI s₀ i j j s) (fun _ => 256) (fun _ _ => by decide)
    (fun _ _ _ _ _ => rfl) (coef_piece i)) (end_piece i)

theorem main_piece : Piece Pre Pub (PI · 0) (fun s₀ s => PI s₀ (K s₀) s) (.loop hbpPoly .ne) :=
  loopN (fun i s₀ s => PI s₀ i s) K (fun s₀ hp => by have := hp.facts; omega_arith) (fun _ _ _ _ hq => hq.eK)
    poly_piece

/-! ## The function -/

theorem body_piece : Piece Pre Pub (fun s₀ s => s = P0 s₀)
    (fun s₀ s => LeafEnd s₀ [yR s₀] s ∧ PI s₀ (K s₀) s)
    (.seq (.block hbpZeroInit) (.seq (.loop (.block hbpZeroBody) .ne) (.seq (.block hbpSetup) (.loop hbpPoly .ne)))) :=
  (Piece.seq zinit_piece <| Piece.seq zloop_piece <| Piece.seq setup_piece main_piece).mono (fun _ _ _ h => h)
    fun _ _ _ h => ⟨⟨h.frame, h.esp, h.rd, h.wr⟩, h⟩

theorem piece : Piece Pre Pub (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (PI s₀ (K s₀)) s₀ s')
    Impl.MlDsa.X86.Pack.hintBitPack :=
  Piece.leaf (fun s₀ => [yR s₀]) (NoSp.of_all (by decide +kernel))
    (fun _ hp => ⟨hp.sp, by have := hp.sp'; omega_arith⟩) (fun _ hp => hp.wW) (fun _ _ _ _ hq => hq.e0) body_piece

end Pk

/-- Memory with the arguments `0`, `1024`, `80`, `0x2000` and `84` at `0x5004`. -/
def packSatMem : Mem := fun a =>
  if a = 0x5009 then 4 else if a = 0x500c then 80 else if a = 0x5011 then 0x20 else if a = 0x5014 then 84 else 0

theorem packSat_hint : ∀ t < 256 * 4, coeffAt packSatMem 0 t = 0 := by
  intro t ht
  rw [coeffAt_eq, Mem.readW_congr (m' := fun _ => 0) fun i hi => ?_, ← coeffAt_eq, coeffAt_zero]
  have hlt : (coeffAddr 0 t + BitVec.ofNat 64 i).toNat < 0x1000 := by
    show (0 + BitVec.ofNat 64 (4 * t) + BitVec.ofNat 64 i).toNat < 0x1000
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show BitVec.toNat (0 : Addr) = 0 from rfl]
    omega_arith
  generalize coeffAddr 0 t + BitVec.ofNat 64 i = a at hlt
  simp only [packSatMem]
  split_ifs with h1 h2 h3 h4 <;> first
    | rfl
    | (subst_vars; exact absurd hlt (by decide))

theorem hintBitPack_verified :
    Verified X86.target Impl.MlDsa.X86.Pack.hintBitPack (hintBitPackContract X86.abi 16) := by
  refine Piece.verified ((Pk.piece.pre_mono (fun _ h => Pk.Pre.of h)
    fun s s' h _ hq => Pk.Pub.of (Pk.Pre.of h) hq).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · obtain ⟨habi, -, -, s, hinv, hm, -⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [hintBitPackContract, hintBitPackSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    have hp := Pk.Pre.of h₀
    rw [Proof.MlKem.bytesAt_congr (Proof.MlKem.X86.leaf_keep (r := ⟨wA s₀, Pk.yL s₀⟩) hm
      (hp.wW _ List.mem_cons_self).1 (by dsimp only; have := hp.w_fit; omega_arith))]
    exact hinv.y.trans (hintBitPack_hpS _ _ _).symm
  · let st := satState packSatMem [⟨0, 4096⟩] [⟨0x2000, 84⟩, ⟨0x5004, 20⟩]
    have a0 : arg st 0 = 0 := by decide
    have a1 : arg st 1 = 1024 := by decide
    have a2 : arg st 2 = 80 := by decide
    have a3 : arg st 3 = 0x2000 := by decide
    have a4 : arg st 4 = 84 := by decide
    have e : argAddr st 0 = 0x5004 := by decide
    refine ⟨st, ?_⟩
    sig_pre [hintBitPackContract, hintBitPackSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [a0, a1, a2, a3, a4, e]
    refine ⟨by decide, by decide, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide,
      by decide, by decide, ?_⟩
    all_goals first
      | exact Region.disjoint_of_sep (by decide)
      | (rw [hintOnes_of_zero fun t ht => by
          rw [show BitVec.setWidth 64 (0 : BitVec 32) = 0 from rfl]
          exact packSat_hint t (by simp at ht; omega_arith)]
         exact Nat.zero_le _)

end VG.Proof.MlDsa.X86.Pack.Hint

end

end

/-!
# ML-DSA signing on x86 (32-bit): the primitives it calls

The verified x86 implementations of the primitives (`Impl.MlDsa.X86.Sign.prims`), and what the
proofs of signing need of them (`prims_ok`): their contracts, with 16 bytes of
stack (56 for the samplers); that they never write `esp`; and, of the two
samplers whose result signing branches on, what they return, from their own
proofs (`Fin` of `RejNtt.lean` and `BallTop.lean`): 1 exactly when the loop
over the output they squeeze (1008 and 272 bytes) finishes, which is within
`maxBounds`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sign

open VG VG.X86
open VG.Impl.MlDsa.X86.Sign
open VG.Proof.MlKem.X86 (Piece)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The samplers' results -/

section
open VG.Proof.MlDsa.Sample VG.Proof.MlDsa.X86.Sample

/-- Whether `vg_mldsa_rej_ntt_poly` succeeds on a seed. -/
def rejF (B : List Byte) : Bool := decide ((rnFold [] (G B 1008)).length = 256)

/-- Whether `vg_mldsa_sample_in_ball` succeeds on `τ` and a seed. -/
def ballF (τ : Nat) (B : List Byte) : Bool := decide ((ballFold τ (H B 272)).2 = 256)

theorem rej_ret (s : State) (h : (rejNTTContract X86.abi 56).pre s) (t : List Leak) (s' : State)
    (e : Exec isa Impl.MlDsa.X86.Sample.rejNTT s t s') :
    s'.gpr .eax = if rejF (bytesAt s.mem ((arg s 0).setWidth 64) 34) then 1 else 0 := by
  obtain ⟨t', s'', e', hq⟩ := RejNtt.piece.wp s s (RejNtt.Pre.of h) rfl
  obtain ⟨-, rfl⟩ := Exec.det e e'
  obtain ⟨-, -, -, sf, hfin, -, hax⟩ := hq
  have hl := hfin.len
  have eL : RejNtt.LA (RejNtt.L.Msg s) 336 = rnFold [] (G (RejNtt.L.Msg s) 1008) := by
    simp only [RejNtt.LA]; rw [List.take_of_length_le (by rw [RejNtt.X_length])]
  rw [hax, hfin.eax, eL]
  rw [eL] at hl
  show _ = if decide ((rnFold [] (G (RejNtt.L.Msg s) 1008)).length = 256) = true then 1 else 0
  by_cases e : (rnFold [] (G (RejNtt.L.Msg s) 1008)).length = 256
  · rw [e, decide_eq_true rfl]; rfl
  · rw [Nat.div_eq_of_lt (by omega_using [hl, e]), decide_eq_false e]; rfl

theorem ball_ret (s : State) (h : (sampleInBallContract X86.abi 56).pre s) (t : List Leak) (s' : State)
    (e : Exec isa Impl.MlDsa.X86.Sample.sampleInBall s t s') :
    s'.gpr .eax = if ballF (arg s 2).toNat (bytesAt s.mem ((arg s 0).setWidth 64) (arg s 1).toNat) then 1 else 0 := by
  obtain ⟨t', s'', e', hq⟩ := Ball.piece.wp s s (Ball.QPre.of h) rfl
  obtain ⟨-, rfl⟩ := Exec.det e e'
  obtain ⟨-, -, -, sf, hfin, -, hax⟩ := hq
  have hl : (Ball.S' s 264).2 ≤ 256 := Ball.st_le _ _ _
  rw [hax, hfin.eax]
  rw [Ball.S'_all] at hl ⊢
  show _ = if decide ((ballFold (Ball.τ s) (H (Ball.L.Msg s) 272)).2 = 256) = true then 1 else 0
  by_cases e : (ballFold (Ball.τ s) (H (Ball.L.Msg s) 272)).2 = 256
  · rw [e, decide_eq_true rfl]; rfl
  · rw [Nat.div_eq_of_lt (by omega_using [hl, e]), decide_eq_false e]; rfl

theorem rejMax (B : List Byte) (h : rejF B = true) : (rejNTTPoly maxBounds.rejNTT B).isSome := by
  simp only [rejF, decide_eq_true_eq] at h
  rw [rejNTTPoly_mono (show 1008 ≤ maxBounds.rejNTT by decide) (rejNTT_some h)]; rfl

theorem ballMax : BallF ballF := fun τ B h => by
  simp only [ballF, decide_eq_true_eq] at h
  rw [sampleInBall_mono (show 272 ≤ maxBounds.ball by decide) (sampleInBall_some τ (by decide) h)]; rfl

end

theorem cok {c : Prog isa} (h₁ : c.allInstrs (fun i => !Taint.clobbers i .esp) = true) (h₂ : stackUse c ≤ 56) : COk c :=
  ⟨NoSp.of_all h₁, h₂⟩

/-- The primitives satisfy what the proofs of signing need of them. -/
def prims_ok : PrimsOk prims where
  ntt := Proof.MlDsa.X86.Arith.NttFwd.verified
  invNtt := Proof.MlDsa.X86.Arith.NttInvP.verified
  mul := Proof.MlDsa.X86.Arith.mul_verified
  mulAdd := Proof.MlDsa.X86.Arith.mulAdd_verified
  add := Proof.MlDsa.X86.Arith.add_verified
  sub := Proof.MlDsa.X86.Arith.sub_verified
  expandMask := Proof.MlDsa.X86.Sample.ExpandMask.verified
  highBits := Proof.MlDsa.X86.Round.highBits_verified
  lowBits := Proof.MlDsa.X86.Round.lowBits_verified
  normLt := Proof.MlDsa.X86.Round.normLt_verified
  makeHint := Proof.MlDsa.X86.Round.makeHint_verified
  simpleBitPack := Proof.MlDsa.X86.Pack.SimpleBitPack.verified
  bitPack := Proof.MlDsa.X86.Pack.BitPack.verified
  bitUnpack := Proof.MlDsa.X86.Pack.Unpack.BU.verified
  hintBitPack := Proof.MlDsa.X86.Pack.Hint.hintBitPack_verified
  rejF := rejF
  rejNTT := verified_withRet Proof.MlDsa.X86.Sample.RejNtt.verified rej_ret
  rejMax := rejMax
  ballF := ballF
  ball := verified_withRet Proof.MlDsa.X86.Sample.Ball.verified ball_ret
  ballMax := ballMax
  ok := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact cok (by lit_decide) (by lit_decide)

end VG.Proof.MlDsa.X86.Sign

end

end

/-! ### `MlDsa.X86.Sign.Final`, which only this module used -/

section

/-! ### `MlDsa.X86.Sign.PhaseL`, which only this module used -/

section

/-!
# ML-DSA signing on x86 (32-bit): the rejection sampling loop

Iteration `t` runs the commitment, `SampleInBall`, and the checks if it
succeeded, and ends with `CNT ← CNT - 1` (`iter_piece`). The loop runs `NI`
iterations (`loop_piece`): after `t < NI` of them, iteration `t` is next
(`IT`); after all of them, the last one's outcome is in `OK`, with `c̃`, `z`
and the hint if it succeeded (`Fin`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sign

open VG VG.X86
open VG.Impl.MlKem.X86 (Buf at_)
open VG.Impl.MlDsa.X86.Sign
open VG.Proof.MlKem.X86 (Piece Only)
open VG.Proof.MlKem.X86.Top
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

variable {p : Params} {P : Prims}

/-- The outcome of the last iteration, `u`. -/
structure Fin' (p : Params) (F : PrimsOk P) (u : Nat) (s₀ s : State) : Prop where
  ctx : Ctx (Y p) s₀ s
  run : Run p F u s₀
  ok : scw s₀ s oOK = if (F.ballF p.τ (CTv p s₀ (p.ℓ * u)) && decide (passS p u s₀)) then 1 else 0
  out : F.ballF p.τ (CTv p s₀ (p.ℓ * u)) = true → passS p u s₀ →
    Fam s₀ s.mem (yB p) p.ℓ (Zv p s₀ (p.ℓ * u)) ∧ HF s₀ s.mem p.k (Hv p s₀ (p.ℓ * u)) ∧
      bytesAt s.mem (Buf.addr s₀ (sc oCT (cLen p))) (cLen p) = CTv p s₀ (p.ℓ * u)
  none : F.ballF p.τ (CTv p s₀ (p.ℓ * u)) = false → sampleInBall p.τ minBounds.ball (CTv p s₀ (p.ℓ * u)) = none

/-- After `t` iterations. -/
structure LI (p : Params) (F : PrimsOk P) (t : Nat) (s₀ s : State) : Prop where
  good : Good p s₀
  le : t ≤ NI p F s₀
  it : t < NI p F s₀ → IT p t s₀ s
  fin : t = NI p F s₀ → Fin' p F (NI p F s₀ - 1) s₀ s

/-- A store to the word at `o`, which keeps the flags. -/
theorem wp_stscZ {s₀ s : State} (hp : TPre (Y p) s₀) (h : Ctx (Y p) s₀ s) {o : Nat} (hc : (Y p).okW (sc o 4) = true)
    {r : Reg} {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Ctx (Y p) s₀ s' → (∀ x, s'.gpr x = s.gpr x) → s'.zf = s.zf →
      s'.mem = s.mem.writeW (Buf.addr s₀ (sc o 4)) (s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.store (at_ .esi o) r :: is)) s Q := by
  obtain ⟨hc₁, hc₂⟩ := Lay.okW_iff.mp hc
  have hin : InRegions s.wr (Buf.addr s₀ (sc o 4)) 4 := by
    have := Buf.inRegW hp hc₁ hc₂ h.wr (o := 0) (n := 4) (Nat.le_refl _)
    simpa using this
  refine VG.Proof.MlKem.X86.wp_store (by rw [ea_sc h o 4]; exact hin) ?_
  have c := ctx_write hp h hc (w := 32) (by decide) (s.gpr r)
  refine k _ ?_ (fun _ => rfl) rfl (by rw [ea_sc h o 4])
  rw [ea_sc h o 4]; exact c

theorem ofNat_sub_one {x : Nat} (h1 : 1 ≤ x) (h2 : x < 2 ^ 32) : BitVec.ofNat 32 x - 1 = BitVec.ofNat 32 (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have : (1 : BitVec 32).toNat = 1 := rfl
  rw [this]
  omega_arith

/-- `CNT ← CNT - 1`, which sets `ZF` when the loop ends. -/
theorem tail_piece (F : PrimsOk P) (ps : PS p) (t : Nat) :
    SP p (ED p F t) (fun s₀ s => LI p F (t + 1) s₀ s ∧ isa.eval .ne s = some (decide (t + 1 < NI p F s₀)))
      (.block [.mov .eax (.mem (at_ .esi oCNT)), .alu .sub .eax (.imm 1), .store (at_ .esi oCNT) .eax]) := by
  refine blk_piece (fun _ _ _ h => h.kd.ctx) (fun s₀ s hp h => ?_) rfl
  refine wp_ldsc hp h.kd.ctx (sc_ok' ps (by decide) (by decide)) fun s₁ o₁ v₁ => wp_subi fun s₂ o₂ v₂ z₂ => ?_
  have o := o₁.trans o₂
  have c₂ := h.kd.ctx.only o (by simp) (by simp)
  refine wp_stscZ hp c₂ (sc_ok ps (by decide) (by decide)) fun s' c' g' z' m' => WP.block_nil_iff.mpr ?_
  have fr : Frame (FR s₀ [sc oCNT 4] 80) s.mem s'.mem := fr0 hp (by decide) (by
    rw [m', o.mem]; exact frW32 (Y := Y p))
  have hrun := h.run
  have hNI := NI_good (F := F) hrun.1
  have ht := hrun.2
  have hlt := hrun.lt
  have hnext : t + 1 < NI p F s₀ ↔ contS p F t s₀ = true ∧ t + 1 < 814 := by
    rw [hNI]; exact nIt_next _ (by have := ht; rw [hNI] at this; exact this)
  have hcnt : scw s₀ s' oCNT = scw s₀ s oCNT - 1 := by
    rw [scw, m', Mem.readW_writeW_self32, v₂, v₁]
  have hz : isa.eval .ne s' = some (decide (t + 1 < NI p F s₀)) := by
    show s'.zf.map (!·) = _
    rw [z', z₂, v₁, h.cnt]
    cases e : contS p F t s₀
    · simp only [e, Bool.false_eq_true, false_and, iff_false] at hnext
      rw [decide_eq_false hnext]; simp
    · simp only [e, true_and] at hnext
      simp only [↓reduceIte]
      rw [show decide (t + 1 < NI p F s₀) = decide (t + 1 < 814) from decide_eq_decide.mpr hnext]
      by_cases e' : t + 1 < 814
      · rw [decide_eq_true e']
        rw [ofNat_sub_one (by omega_arith) (by omega_arith)]
        have : (BitVec.ofNat 32 (814 - t - 1) == 0) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro h0
          have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)] at this
          exact absurd this (by show ¬ (814 - t - 1 = 0); omega_arith)
        rw [this]; rfl
      · rw [decide_eq_false e', show 814 - t = 1 by omega_arith]; rfl
  refine ⟨⟨hrun.1, ht, fun ht' => ?_, fun ht' => ?_⟩, hz⟩
  · have hc : contS p F t s₀ = true := (hnext.mp ht').1
    refine ⟨h.kd.keep hp ps c' (by decide) fr (by ofsd), ?_, ?_, (hnext.mp ht').2⟩
    · rw [scw, keepW' hp (by decide) fr (sc_ok' ps (by decide) (by decide)) (by ofsd)]; exact h.kap hc
    · rw [hcnt, h.cnt, hc]
      simp only [↓reduceIte]
      rw [ofNat_sub_one (by omega_arith) (by omega_arith), Nat.sub_sub]
  · rw [← ht', Nat.add_sub_cancel]
    refine ⟨c', hrun, ?_, fun hb hq => ?_, h.none⟩
    · rw [scw, keepW' hp (by decide) fr (sc_ok' ps (by decide) (by decide)) (by ofsd)]; exact h.ok
    · obtain ⟨f1, f2, f3⟩ := h.out hb hq
      have := ps.hcLen
      exact ⟨f1.keep hp ps (by decide) fr (by simp only [nS, yB]; omega_arith) (by ofsd),
        f2.keep hp ps (by decide) fr (by simp only [nS]; omega_arith) (by ofsd),
        by rw [keepB hp (by decide) fr (by ofsd) (by ofsd), f3]⟩

/-- `OK ← 0` and `CNT ← 1`, when `SampleInBall` failed. -/
theorem ballFail_piece (F : PrimsOk P) (ps : PS p) (t : Nat) :
    SP p (fun s₀ s => (∃ s', IB p F t s₀ s' ∧ Ctx (Y p) s₀ s ∧ s.mem = s'.mem ∧ s.zf = some (!ballB p F t s₀)) ∧
      ballB p F t s₀ = false) (ED p F t) (.block (st32 oOK 0 ++ st32 oCNT 1)) := by
  refine blk_piece (fun _ _ _ h => h.1.choose_spec.2.1) (fun s₀ s hp h => ?_) rfl
  obtain ⟨⟨s', ib, c, m, _⟩, hb⟩ := h
  have hf : F.ballF p.τ (CTv p s₀ (p.ℓ * t)) = false := by rw [← ballB_of ib.run]; exact hb
  have kd := ib.cc.cw.cm.it.kd.keep hp ps c (N := 0) (bs := []) (by decide) (by rw [m]; exact Frame.refl _ _)
    (by simp)
  refine wp_st32 hp c (sc_ok ps (by decide) (by decide)) 0 fun s₁ c₁ f₁ v₁ => ?_
  rw [← List.append_nil (st32 oCNT 1)]
  refine wp_st32 hp c₁ (sc_ok ps (by decide) (by decide)) 1 fun s₂ c₂ f₂ v₂ => WP.block_nil_iff.mpr ?_
  have kd₁ := kd.keep hp ps c₁ (N := 80) (by decide) (fr0 hp (by decide) f₁) (by ofsd)
  have hc : contS p F t s₀ = false := by simp only [contS, contV, hf, Bool.false_and]
  refine ⟨kd₁.keep hp ps c₂ (N := 80) (by decide) (fr0 hp (by decide) f₂) (by ofsd), ib.run, by rw [hc, v₂]; rfl,
    (fun e => by rw [hc] at e; cases e), ?_, (fun e => by rw [hf] at e; cases e), fun _ => ib.no hf⟩
  rw [scw, keepW' hp (N := 80) (by decide) (fr0 hp (by decide) f₂) (sc_ok' ps (by decide) (by decide)) (by ofsd), ← scw,
    v₁, hf, Bool.false_and]; rfl

/-- Iteration `t`. -/
theorem iter_piece (F : PrimsOk P) (ps : PS p) (t : Nat) :
    SP p (fun s₀ s => LI p F t s₀ s ∧ t < NI p F s₀)
      (fun s₀ s => LI p F (t + 1) s₀ s ∧ isa.eval .ne s = some (decide (t + 1 < NI p F s₀))) (iter P p) := by
  unfold iter
  refine Piece.seq (B := fun s₀ s => CC p t s₀ s ∧ Run p F t s₀)
    ((sp_pure (Run p F t) (commit_piece F ps t)).mono (fun s₀ s _ h =>
      ⟨⟨h.1.it h.2, fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
        h.1.good, h.2⟩) fun _ _ _ h => h) ?_
  refine Piece.seq (ballCall_piece F ps t) ?_
  refine Piece.seq (ballTest_piece F t) ?_
  refine Piece.seq (Piece.ite (ballB p F t) (fun s₀ s _ h => ?_) (fun s₀ s₀' _ _ hq => ballB_eq ps hq)
    ((checks_piece F ps t).mono (fun s₀ s hp h => ?_) fun _ _ _ h => h) (ballFail_piece F ps t)) (tail_piece F ps t)
  · show s.zf.map (!·) = _
    rw [h.choose_spec.2.2.2]; cases ballB p F t s₀ <;> rfl
  · obtain ⟨⟨s', ib, c, m, _⟩, hb⟩ := h
    have hs : F.ballF p.τ (CTv p s₀ (p.ℓ * t)) = true := by rw [← ballB_of ib.run]; exact hb
    exact ⟨⟨ib.cc.ofMem hp ps c m, ib.run, hs⟩, by rw [m]; exact ib.yes hs⟩

/-- `κ ← 0`, `CNT ← 814`, and the loop. -/
theorem signLoop_piece (F : PrimsOk P) (ps : PS p) :
    SP p (fun s₀ s => KD p s₀ s ∧ Good p s₀) (fun s₀ s => Fin' p F (NI p F s₀ - 1) s₀ s) (Impl.MlDsa.X86.Sign.signLoop P p) := by
  unfold Impl.MlDsa.X86.Sign.signLoop
  refine Piece.seq (B := LI p F 0) ?_ ((loopN (NI p F) (LI p F) (fun s₀ _ => NI_pos (p := p) F s₀)
    (fun s₀ s₀' _ _ hq => NI_eq ps hq) fun t => iter_piece F ps t).mono (fun _ _ _ h => h)
      fun s₀ s _ h => h.fin rfl)
  refine blk_piece (fun _ _ _ h => h.1.ctx) (fun s₀ s hp h => ?_) rfl
  refine wp_st32 hp h.1.ctx (sc_ok ps (by decide) (by decide)) 0 fun s₁ c₁ f₁ v₁ => ?_
  rw [← List.append_nil (st32 oCNT 814)]
  refine wp_st32 hp c₁ (sc_ok ps (by decide) (by decide)) 814 fun s₂ c₂ f₂ v₂ => WP.block_nil_iff.mpr ?_
  have kd₁ := h.1.keep hp ps c₁ (N := 80) (by decide) (fr0 hp (by decide) f₁) (by ofsd)
  have hpos := NI_pos (p := p) F s₀
  refine ⟨h.2, Nat.zero_le _, fun _ => ⟨kd₁.keep hp ps c₂ (N := 80) (by decide) (fr0 hp (by decide) f₂) (by ofsd),
    ?_, v₂, by decide⟩, fun e => absurd e (by omega_arith)⟩
  rw [scw, keepW' hp (N := 80) (by decide) (fr0 hp (by decide) f₂) (sc_ok' ps (by decide) (by decide)) (by ofsd), ← scw,
    v₁]; rfl

end VG.Proof.MlDsa.X86.Sign

end

end

/-! ### `MlDsa.X86.Sign.PhaseO`, which only this module used -/

section

/-!
# ML-DSA signing on x86 (32-bit): the signature

Once an iteration passed, `sig` is `c̃` (`outCopy_piece`), the `BitPack` of
`z` (`packZ_piece`), in range by the check of its norm (`inRange_of_norm`),
and `HintBitPack(h)` (`hpack_piece`), whose 1s are at most `ω` by the check of
their number, and whose leakage, the hint, two runs whose checks pass agree on
(`hint_list`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sign

open VG VG.X86
open VG.Impl.MlKem.X86 (Buf at_ copyW)
open VG.Impl.MlDsa.X86.Sign
open VG.Proof.MlKem.X86 (Piece Only)
open VG.Proof.MlKem.X86.Top
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

variable {p : Params} {P : Prims}

/-! ## `z` in range -/

theorem coeff_val {m : Mem} {a : Addr} {f : Poly} (h : PolyIs m a f) {i : Nat} (hi : i < 256) :
    (coeffAt m a i).toNat = f[i].val := by
  have e := congrArg (·[i]) h.2
  simp only [polyAt, Vector.getElem_ofFn] at e
  rw [← e, Fin.val_ofNat, Nat.mod_eq_of_lt (h.1 i hi)]

theorem inRange_of_norm {m : Mem} {a : Addr} {f : Poly} (h : PolyIs m a f) {B γ : Nat}
    (hn : normRq [f] < B) (hB : B ≤ γ) :
    ∀ i < n, -((γ - 1 : Nat) : Int) ≤ modPm (coeffAt m a i).toNat q ∧ modPm (coeffAt m a i).toNat q ≤ γ := by
  intro i hi
  have := (VG.Proof.MlDsa.Round.normRq_lt f B).mp hn i hi
  rw [getElem!_pos f i hi] at this
  rw [coeff_val h hi]
  simp only [normZq] at this
  omega_using [hB, this]

/-! ## The hint -/

theorem coeff_slot {m : Mem} {s₀ : State} (hp : TPre (Y p) s₀) (ps : PS p) {i j : Nat} (hi : i < p.k) :
    coeffAt m (Buf.addr s₀ (sc (oP 5) (1024 * p.k))) (256 * i + j) = coeffAt m (Buf.addr s₀ (pS (5 + i))) j := by
  have e : Buf.addr s₀ (pS (5 + i)) = Buf.addr s₀ (sc (oP 5) (1024 * p.k)) + BitVec.ofNat 64 (1024 * i) := by
    show Buf.addr s₀ (sc (oP (5 + i)) 1024) = _
    rw [show oP (5 + i) = oP 5 + 1024 * i by simp only [oP]; omega_using []]
    exact addr_off hp (by ofsd) (by ofsd)
  simp only [coeffAt]
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * i + 4 * j = 4 * (256 * i + j) by omega_using []]

theorem hintAt_of {m : Mem} {s₀ : State} (hp : TPre (Y p) s₀) (ps : PS p) {f : Nat → Vector Bool n}
    (h : HF s₀ m p.k f) : hintAt m (Buf.addr s₀ (sc (oP 5) (1024 * p.k))) p.k = (List.range p.k).map f := by
  unfold hintAt
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  apply Vector.ext
  intro j hj
  have e := (h i hi).2 0 (by decide) j hj
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero] at e
  rw [Vector.getElem_ofFn, coeff_slot hp ps hi, e, getElem!_pos (f i) j hj]
  cases (f i)[j] <;> decide

theorem hintOnes_map (k : Nat) (f : Nat → Vector Bool n) :
    hintOnes ((List.range k).map f) = ((List.range k).map fun j => hintOnes [f j]).sum := by
  simp only [hintOnes, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

/-- The coefficients of the hint, as the list `hbitsV` of its bits. -/
theorem hint_list {m : Mem} {s₀ : State} (hp : TPre (Y p) s₀) (ps : PS p) {f : Nat → Vector Bool n}
    (h : HF s₀ m p.k f) :
    (List.range (256 * p.k)).map (fun i => (coeffAt m (Buf.addr s₀ (sc (oP 5) (1024 * p.k))) i).toNat) =
      ((List.range p.k).map f).flatMap fun hi => hi.toList.map Bool.toNat := by
  suffices ∀ k ≤ p.k, (List.range (256 * k)).map (fun i => (coeffAt m (Buf.addr s₀ (sc (oP 5) (1024 * p.k))) i).toNat) =
      ((List.range k).map f).flatMap fun hi => hi.toList.map Bool.toNat from this p.k (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 256 * (k + 1) = 256 * k + 256 by omega_using [], List.range_add, List.map_append, ih (by omega_using [hk]),
      List.range_succ (n := k), List.map_append, List.flatMap_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.length_map, List.length_range] at h₁
    have e := (h k (by omega_using [hk])).2 0 (by decide) j h₁
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero] at e
    simp only [List.getElem_map, List.getElem_range, Function.comp, Vector.getElem_toList, coeff_slot hp ps (by omega_using [hk] : k < p.k),
      e, getElem!_pos (f k) j h₁]
    cases (f k)[j] <;> rfl

/-! ## The signature -/

/-- The `BitPack` of the first `r` polynomials of `z`. -/
abbrev zEnc (p : Params) (s₀ : State) (κ r : Nat) : List Byte :=
  (List.range r).flatMap fun j => bitPack ((Zv p s₀ κ j).map fun c => modPm c.val q) (p.γ₁ - 1) p.γ₁

/-- Before the signature, the last iteration `U s₀` having passed; with the
first `r` polynomials of `z` packed after `c̃` in `sig`. -/
structure OS (p : Params) (F : PrimsOk P) (U : State → Nat) (r : Nat) (s₀ s : State) : Prop where
  ctx : Ctx (Y p) s₀ s
  fy : Fam s₀ s.mem (yB p) p.ℓ (Zv p s₀ (p.ℓ * U s₀))
  fh : HF s₀ s.mem p.k (Hv p s₀ (p.ℓ * U s₀))
  run : Run p F (U s₀) s₀
  ball : F.ballF p.τ (CTv p s₀ (p.ℓ * U s₀)) = true
  pass : passS p (U s₀) s₀
  ok1 : scw s₀ s oOK = 1
  sig : bytesAt s.mem (Buf.addr s₀ (bSig 0 (cLen p + zLen p * r))) (cLen p + zLen p * r) =
    CTv p s₀ (p.ℓ * U s₀) ++ zEnc p s₀ (p.ℓ * U s₀) r

/-- A write of `sig` keeps `z` and the hint. -/
theorem sigKeep {s₀ : State} (hp : TPre (Y p) s₀) (ps : PS p) {m m' : Mem} {fz : Nat → Poly} {fh : Nat → Vector Bool n}
    (hz : Fam s₀ m (yB p) p.ℓ fz) (hh : HF s₀ m p.k fh) {bs : List Buf} {N : Nat} (hN : N ≤ 80)
    (fr : Frame (FR s₀ bs N) m m') (hb : ∀ c ∈ bs, (Y p).ok c = true ∧ c.arg = 3) :
    Fam s₀ m' (yB p) p.ℓ fz ∧ HF s₀ m' p.k fh ∧
      m'.readW (Buf.addr s₀ (sc oOK 4)) 32 = m.readW (Buf.addr s₀ (sc oOK 4)) 32 :=
  ⟨hz.keep hp ps hN fr (by simp only [nS, yB]; omega_using []) fun c hc => ⟨(hb c hc).1, fun e => by
      rw [(hb c hc).2] at e; cases e⟩,
    hh.keep hp ps hN fr (by simp only [nS]; omega_using []) fun c hc => ⟨(hb c hc).1, fun e => by
      rw [(hb c hc).2] at e; cases e⟩,
    keepW' hp hN fr (sc_ok' ps (by decide) (by decide)) fun c hc => ⟨(hb c hc).1, fun e => by
      rw [(hb c hc).2] at e; cases e⟩⟩

/-- Before the signature, the last iteration `U s₀` having passed. -/
structure OI (p : Params) (F : PrimsOk P) (U : State → Nat) (s₀ s : State) : Prop where
  ctx : Ctx (Y p) s₀ s
  fy : Fam s₀ s.mem (yB p) p.ℓ (Zv p s₀ (p.ℓ * U s₀))
  fh : HF s₀ s.mem p.k (Hv p s₀ (p.ℓ * U s₀))
  run : Run p F (U s₀) s₀
  ball : F.ballF p.τ (CTv p s₀ (p.ℓ * U s₀)) = true
  pass : passS p (U s₀) s₀
  ok1 : scw s₀ s oOK = 1
  ct : bytesAt s.mem (Buf.addr s₀ (sc oCT (cLen p))) (cLen p) = CTv p s₀ (p.ℓ * U s₀)

/-- `c̃` to `sig`. -/
theorem outCopy_piece (F : PrimsOk P) (ps : PS p) (U : State → Nat) :
    SP p (OI p F U) (OS p F U 0) (copyW SC (sc oCT (cLen p)) (bSig 0 (cLen p)) (cLen p / 4)) := by
  have hc := ps.hcLen
  have e4 : 4 * (cLen p / 4) = cLen p := by omega_using [hc]
  have e : copyW SC (sc oCT (cLen p)) (bSig 0 (cLen p)) (cLen p / 4) =
      copyW SC ⟨SC, oCT, 4 * (cLen p / 4)⟩ ⟨3, 0, 4 * (cLen p / 4)⟩ (cLen p / 4) := rfl
  rw [e]
  refine copy_piece SC oCT 3 0 (cLen p / 4) (by omega_using [hc]) (by omega_using [hc]) (by ofsd) (fun _ _ _ h => h.ctx)
    fun s₀ s s' hp h c' fr hb => ?_
  have fr' : Frame (FR s₀ [⟨3, 0, 4 * (cLen p / 4)⟩] 80) s.mem s'.mem := fr.mono (by simp)
  have hk := sigKeep hp ps h.fy h.fh (by decide) fr' fun c hc => by
    rw [List.mem_singleton] at hc; subst hc; exact ⟨by ofsd, rfl⟩
  refine ⟨c', hk.1, hk.2.1, h.run, h.ball, h.pass, by rw [scw, hk.2.2]; exact h.ok1, ?_⟩
  rw [e4] at hb
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [show zEnc p s₀ (p.ℓ * U s₀) 0 = [] from rfl, List.append_nil]
  exact hb.trans h.ct

/-- `BitPack(z[r], γ₁ - 1, γ₁)` to `sig`. -/
theorem packZ_piece (F : PrimsOk P) (ps : PS p) (U : State → Nat) (r : Nat) (hr : r < p.ℓ) :
    SP p (OS p F U r) (OS p F U (r + 1)) (packZ P p r) := by
  have hz := ps.hzLen
  have hβ := ps.hβ
  have hm : zLen p * r + zLen p ≤ zLen p * p.ℓ := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
  have hc := ps.hcLen
  refine bp_piece F.bitPack (F.ok _ (by simp)) (p.γ₁ - 1) p.γ₁ (zLen p) ps.hz.1 ps.hz.2 ⟨by omega_arith, by omega_arith, by omega_using [hz]⟩
    SC (oP (yB p + r)) 3 (sigZ p r) (by ofsd) (fun s₀ s _ h => ⟨h.ctx, (fam_at h.fy hr).1,
      inRange_of_norm (fam_at h.fy hr) (h.pass.1 r hr) (by omega_using [])⟩) fun s₀ s s' hp h c' fr hb => ?_
  have hk := sigKeep hp ps h.fy h.fh (by decide) fr fun c hc => by
    rw [List.mem_singleton] at hc; subst hc; exact ⟨by ofsd, rfl⟩
  refine ⟨c', hk.1, hk.2.1, h.run, h.ball, h.pass, by rw [scw, hk.2.2]; exact h.ok1, ?_⟩
  rw [bytes_split hp s'.mem (o' := sigZ p r) (l₁ := cLen p + zLen p * r) (l₂ := zLen p) (by simp only [sigZ]; omega_using []) (by rw [Nat.mul_succ]; omega_using [])
    (by ofsd) (by ofsd), keepBytes hp (N := 80) (by show 80 + 16 ≤ 96; decide) (b := ⟨3, 0, cLen p + zLen p * r⟩) (by ofsd) fr, h.sig, hb,
    (fam_at h.fy hr).2, List.append_assoc]
  simp only [zEnc, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The signature, of the last iteration `U s₀`. -/
abbrev sigV (p : Params) (s₀ : State) (κ : Nat) : List Byte :=
  CTv p s₀ κ ++ zEnc p s₀ κ p.ℓ ++ hintBitPack p.ω p.k ((List.range p.k).map (Hv p s₀ κ))

/-- `HintBitPack(h)` to `sig`. -/
theorem hpack_piece (F : PrimsOk P) (ps : PS p) (U : State → Nat)
    (hU : ∀ s₀ s₀', TPre (Y p) s₀ → TPre (Y p) s₀' → SPub p s₀ s₀' → U s₀ = U s₀') :
    SP p (OS p F U p.ℓ) (fun s₀ s => Ctx (Y p) s₀ s ∧ scw s₀ s oOK = 1 ∧
      bytesAt s.mem (Buf.addr s₀ (bSig 0 p.sigLen)) p.sigLen = sigV p s₀ (p.ℓ * U s₀))
      (hintBitPackAt P (sc (oP 5) (1024 * p.k)) p.ω (bSig (sigH p) (p.ω + p.k))) := by
  have hz := ps.hzLen
  have hc := ps.hcLen
  have hsl := ps.hsigLen
  unfold hintBitPackAt
  rw [show (sc (oP 5) (1024 * p.k)).len / 4 = 256 * p.k by show 1024 * p.k / 4 = _; omega_using []]
  refine hbp_piece F.hintBitPack (F.ok _ (by simp)) p.ω p.k ps.hhint SC (oP 5) 3 (sigH p) (by ofsd)
    (fun s₀ s hp h => ⟨h.ctx, ?_⟩) (fun s₀ s₀' s s' hp hp' hq h h' => ?_) fun s₀ s s' hp h c' fr hb =>
      ⟨c', by rw [scw, (sigKeep hp ps h.fy h.fh (by decide) fr fun c hc => by
        rw [List.mem_singleton] at hc; subst hc; exact ⟨by ofsd, rfl⟩).2.2]; exact h.ok1, ?_⟩
  · rw [hintAt_of hp ps h.fh, hintOnes_map]; exact h.pass.2.2.2
  · rw [hint_list hp ps h.fh, hint_list hp' ps h'.fh, ← hU s₀ s₀' hp hp' hq]
    exact (((run_at ps hq h.run).2 h.ball).2 h.pass)
  · rw [bytes_split hp s'.mem (o' := sigH p) (l₁ := cLen p + zLen p * p.ℓ) (l₂ := p.ω + p.k) (by simp only [sigH]; omega_using [])
      (by omega_using [hsl]) (by ofsd) (by ofsd), keepBytes hp (N := 80) (by show 80 + 16 ≤ 96; decide)
      (b := ⟨3, 0, cLen p + zLen p * p.ℓ⟩) (by ofsd) fr, h.sig, hb, hintAt_of hp ps h.fh]

/-- The signature. -/
theorem output_piece (F : PrimsOk P) (ps : PS p) (U : State → Nat)
    (hU : ∀ s₀ s₀', TPre (Y p) s₀ → TPre (Y p) s₀' → SPub p s₀ s₀' → U s₀ = U s₀') :
    SP p (OI p F U) (fun s₀ s => Ctx (Y p) s₀ s ∧ scw s₀ s oOK = 1 ∧
      bytesAt s.mem (Buf.addr s₀ (bSig 0 p.sigLen)) p.sigLen = sigV p s₀ (p.ℓ * U s₀)) (output P p) := by
  unfold output
  refine (outCopy_piece F ps U).seq (Piece.seq ?_ (hpack_piece F ps U hU))
  have := seqR_piece (p := p) (I := OS p F U) 0 p.ℓ fun r _ hr => packZ_piece F ps U r (by omega_using [hr])
  simpa using this

end VG.Proof.MlDsa.X86.Sign

end

end

/-!
# ML-DSA signing on x86 (32-bit): the body

After `ExpandA`, the rest (`rest_piece`: the private key, the loop, and the
signature if the last iteration passed) leaves `OK`, and `sig` if it is 1, as
`Sign_internal` says (`Outcome`, `rest_outcome`): 1 with the signature within
`maxBounds` if the last iteration passed, and 0 with `Sign_internal` failing
within `minBounds` if `SampleInBall` failed or the 814 iterations were
rejected; and 0 at once if an entry of `Â` failed (`body_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sign

open VG VG.X86
open VG.Impl.MlKem.X86 (Buf at_)
open VG.Impl.MlDsa.X86.Sign
open VG.Proof.MlKem.X86 (Piece Only P0)
open VG.Proof.MlKem.X86.Top
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

variable {p : Params} {P : Prims}

/-! ## `Sign_internal` -/

section
variable {s₀ : State}

theorem signMu_min_A (h : ∃ e < p.k * p.ℓ, rejNTTPoly minBounds.rejNTT (seedE p s₀ e) = none) :
    signMu p minBounds (skOf p s₀) (muOf s₀) (rndOf s₀) = none := by
  obtain ⟨e, he, hn⟩ := h
  have hl : 0 < p.ℓ := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; omega_using [he]
  exact signMu_none_A (expandA_none ⟨e / p.ℓ, (Nat.div_lt_iff_lt_mul hl).mpr he, e % p.ℓ, Nat.mod_lt _ hl, hn⟩)

theorem signMu_min_L (hA : expandA p maxBounds (rhoV (skOf p s₀)) = some (amat p (Av (skOf p s₀))))
    (hL : loopV p (skOf p s₀) (muOf s₀) (rndOf s₀) minBounds minBounds.sign 0 = none) :
    signMu p minBounds (skOf p s₀) (muOf s₀) (rndOf s₀) = none := by
  cases e : expandA p minBounds (rhoV (skOf p s₀)) with
  | none => exact signMu_none_A e
  | some A' =>
    have := expandA_mono (show minBounds.rejNTT ≤ maxBounds.rejNTT by decide) e
    rw [hA] at this
    obtain rfl := (Option.some.inj this).symm
    exact signMu_none_L e hL

theorem sigOf_eq (κ : Nat) :
    sigOf p (CTv p s₀ κ, (List.range p.ℓ).map (Zv p s₀ κ), (List.range p.k).map (Hv p s₀ κ)) = sigV p s₀ κ := by
  simp only [sigOf, sigEncode, sigV, zEnc, List.flatMap_map, List.map_map]
  rfl

end

/-! ## The rest -/

/-- After the rest, the last iteration being `NI - 1`. -/
structure RD (p : Params) (F : PrimsOk P) (s₀ s : State) : Prop where
  ctx : Ctx (Y p) s₀ s
  run : Run p F (NI p F s₀ - 1) s₀
  ok : scw s₀ s oOK = if (F.ballF p.τ (CTv p s₀ (p.ℓ * (NI p F s₀ - 1))) && decide (passS p (NI p F s₀ - 1) s₀))
    then 1 else 0
  sig : F.ballF p.τ (CTv p s₀ (p.ℓ * (NI p F s₀ - 1))) = true → passS p (NI p F s₀ - 1) s₀ →
    bytesAt s.mem (Buf.addr s₀ (bSig 0 p.sigLen)) p.sigLen = sigV p s₀ (p.ℓ * (NI p F s₀ - 1))
  none : F.ballF p.τ (CTv p s₀ (p.ℓ * (NI p F s₀ - 1))) = false →
    sampleInBall p.τ minBounds.ball (CTv p s₀ (p.ℓ * (NI p F s₀ - 1))) = none

/-- Whether the last iteration passed, in a run whose `Â` was sampled. -/
def lastB (p : Params) (F : PrimsOk P) (s₀ : State) : Bool :=
  decide (Good p s₀) && F.ballF p.τ (CTv p s₀ (p.ℓ * (NI p F s₀ - 1))) &&
    decide (passS p (NI p F s₀ - 1) s₀)

theorem lastB_eq {F : PrimsOk P} {s₀ s₀' : State} (ps : PS p) (hq : SPub p s₀ s₀') : lastB p F s₀ = lastB p F s₀' := by
  unfold lastB
  by_cases h : Good p s₀
  · have h' := (good_iff ps hq).mp h
    have hr : Run p F (NI p F s₀ - 1) s₀ := ⟨h, by have := NI_pos (p := p) F s₀; omega_using [this]⟩
    obtain ⟨ect, hb⟩ := run_at ps hq hr
    rw [← NI_eq ps hq, ← ect, decide_eq_true h, decide_eq_true h']
    cases e : F.ballF p.τ (CTv p s₀ (p.ℓ * (NI p F s₀ - 1)))
    · simp only [Bool.true_and, Bool.false_and]
    · simp only [Bool.true_and]
      exact decide_eq_decide.mpr (hb e).1
  · have h' : ¬ Good p s₀' := fun h' => h ((good_iff ps hq).mpr h')
    rw [decide_eq_false h, decide_eq_false h', Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and]

/-- Whether `KEYS` was not 0 on entry, or every entry of `Â` was sampled. -/
def okB (p : Params) (F : PrimsOk P) (s₀ : State) : Bool := keysW s₀ != 0 || okE p F.rejF s₀ (p.k * p.ℓ)

theorem keysB_eq {s₀ s₀' : State} (hq : SPub p s₀ s₀') : (keysW s₀ != 0) = (keysW s₀' != 0) := by
  have e := hq.1.2.2
  simp only [keysOf, List.cons.injEq, and_true] at e
  by_cases h₁ : keysW s₀ = 0 <;> by_cases h₂ : keysW s₀' = 0 <;> simp only [h₁, h₂, ↓reduceIte] at e ⊢
  · cases e
  · cases e
  · rw [bne_iff_ne.mpr h₁, bne_iff_ne.mpr h₂]

theorem okB_eq {F : PrimsOk P} {s₀ s₀' : State} (ps : PS p) (hq : SPub p s₀ s₀') : okB p F s₀ = okB p F s₀' := by
  unfold okB; rw [keysB_eq hq, okE_eq ps hq]

/-- With the private key's polynomials and `Â`, sampled or from the caller. -/
structure IC (p : Params) (F : PrimsOk P) (s₀ s : State) : Prop where
  ctx : Ctx (Y p) s₀ s
  ok : scw s₀ s oOK = if okB p F s₀ then 1 else 0
  yes : okB p F s₀ = true → Good p s₀ ∧ DK p p.ℓ p.k p.k s₀ s.mem
  bad : okB p F s₀ = false → ∃ e' < p.k * p.ℓ, rejNTTPoly minBounds.rejNTT (seedE p s₀ e') = none

/-- The private key, the loop, and the signature if the last iteration passed. -/
theorem rest_piece (F : PrimsOk P) (ps : PS p) :
    SP p (fun s₀ s => (∃ s', IC p F s₀ s' ∧ Ctx (Y p) s₀ s ∧ s.mem = s'.mem) ∧
      okB p F s₀ = true) (RD p F) (rest P p) := by
  unfold rest
  refine Piece.seq (B := fun s₀ s => KD p s₀ s ∧ Good p s₀) ((sp_pure (Good p) (rpp_piece ps)).mono
    (fun s₀ s _ h => ?_) fun _ _ _ h => h) ?_
  · obtain ⟨⟨s', ia, c, m⟩, hg⟩ := h
    exact ⟨⟨c, by rw [m]; exact (ia.yes hg).2⟩, (ia.yes hg).1⟩
  refine Piece.seq (signLoop_piece F ps) ?_
  refine okIte_piece (sc_ok' ps (by decide) (by decide)) (lastB p F) (fun s₀ s _ h => ⟨h.ctx, ?_⟩)
    (fun s₀ s₀' _ _ hq => lastB_eq ps hq) ?_ ?_
  · rw [h.ok]; simp only [lastB, decide_eq_true h.run.1, Bool.true_and]
  · let U : State → Nat := fun s₀ => NI p F s₀ - 1
    let φ : State → Prop := fun s₀ => Run p F (U s₀) s₀ ∧ F.ballF p.τ (CTv p s₀ (p.ℓ * U s₀)) = true ∧
      passS p (U s₀) s₀
    refine ((sp_pure φ (output_piece F ps U fun s₀ s₀' _ _ hq => by
      simp only [U, NI_eq ps hq])).mono (fun s₀ s hp h => ?_) fun s₀ s _ h => ?_)
    · obtain ⟨⟨s', fn, c, m⟩, hb⟩ := h
      simp only [lastB, Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨_, hs⟩, hq⟩ := hb
      obtain ⟨f1, f2, f3⟩ := fn.out hs hq
      refine ⟨⟨c, by rw [m]; exact f1, by rw [m]; exact f2, fn.run, hs, hq, ?_, by rw [m]; exact f3⟩, fn.run, hs, hq⟩
      rw [scw, m, ← scw, fn.ok, hs, decide_eq_true hq]; rfl
    · obtain ⟨⟨c, ok1, sg⟩, hr, hs, hq⟩ := h
      refine ⟨c, hr, by rw [ok1, hs, decide_eq_true hq]; rfl, fun _ _ => sg, fun e => by rw [hs] at e; cases e⟩
  · refine nil_piece fun s₀ s _ h => ?_
    obtain ⟨⟨s', fn, c, m⟩, hb⟩ := h
    refine ⟨c, fn.run, by rw [scw, m, ← scw]; exact fn.ok, fun hs hq => ?_, fn.none⟩
    simp only [lastB, decide_eq_true fn.run.1, hs, decide_eq_true hq] at hb
    cases hb

/-- What the rest leaves is `Sign_internal`'s outcome. -/
theorem rest_outcome {F : PrimsOk P} (ps : PS p) {s₀ s : State} (h : RD p F s₀ s) :
    Outcome (fun b => signMu p b (skOf p s₀) (muOf s₀) (rndOf s₀)) (scw s₀ s oOK)
      (bytesAt s.mem (Buf.addr s₀ (bSig 0 p.sigLen)) p.sigLen) := by
  have hg := h.run.1
  have hA := expandA_good hg
  have hNI := NI_good (F := F) hg
  have hpos := NI_pos (p := p) F s₀
  have hlt := h.run.lt
  have hc := h.run.cont
  cases hs : F.ballF p.τ (CTv p s₀ (p.ℓ * (NI p F s₀ - 1)))
  · refine .inr ⟨by rw [h.ok, hs, Bool.false_and]; rfl, signMu_min_L hA ?_⟩
    exact loopV_none_ball ps.hok F.ballMax hc (h.none hs)
  · by_cases hq : passS p (NI p F s₀ - 1) s₀
    · refine .inl ⟨by rw [h.ok, hs, decide_eq_true hq]; rfl, maxBounds, ?_⟩
      rw [h.sig hs hq, ← sigOf_eq]
      exact signMu_some hA (loopV_pass ps.hok F.ballMax (by show _ < 1000; omega_using [hlt]) hc hs hq)
    · refine .inr ⟨by rw [h.ok, hs, decide_eq_false hq]; rfl, signMu_min_L hA ?_⟩
      have hcu : contS p F (NI p F s₀ - 1) s₀ = true := by
        simp only [contS, contV, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨hs, hq⟩
      have hn : NI p F s₀ - 1 + 1 < NI p F s₀ ↔ contS p F (NI p F s₀ - 1) s₀ = true ∧ NI p F s₀ - 1 + 1 < 814 := by
        rw [hNI]; exact nIt_next _ (by have : NI p F s₀ - 1 < NI p F s₀ := by omega_using [hpos]
                                       rw [hNI] at this; exact this)
      have hu : NI p F s₀ - 1 = 813 := by
        by_contra hne
        exact absurd (hn.mpr ⟨hcu, by omega_using [hlt, hne]⟩) (by omega_using [])
      refine loopV_none_exh ps.hok F.ballMax fun j hj => ?_
      rcases (by omega_using [hu, hj] : j < NI p F s₀ - 1 ∨ j = NI p F s₀ - 1) with hj' | rfl
      · exact hc j hj'
      · exact hcu

/-! ## The body -/

/-- What signing returns, and leaves in `sig`, from the initial state `s₀`. -/
def Done (p : Params) (s₀ s : State) : Prop :=
  Outcome (fun b => signMu p b (skOf p s₀) (muOf s₀) (rndOf s₀)) (s.gpr .eax)
    (bytesAt s.mem (Buf.addr s₀ (bSig 0 p.sigLen)) p.sigLen)

theorem ldsc_tt : (VG.X86.taint.check (τr [.esp]) (.block [.mov .esi (.mem (at_ .esp (20 + 4 * SC)))])
    (VG.X86.taint.hintOf (τr [.esp]) (.block [.mov .esi (.mem (at_ .esp (20 + 4 * SC)))]))).isSome = true := by
  native_taint_decide

/-- `esi ← scratch`, which leaves memory as the leaf's push did. -/
theorem ldscM_piece :
    SP p (fun s₀ s => s = P0 s₀) (fun s₀ s => Ctx (Y p) s₀ s ∧ s.mem = (P0 s₀).mem)
      (.block [.mov .esi (.mem (at_ .esp (20 + 4 * SC)))]) where
  wp s₀ s hp e := by
    subst e
    have ea : (P0 s₀).ea (at_ .esp (20 + 4 * SC)) = argAddr s₀ SC := VG.Proof.MlKem.X86.P0_argAddr s₀ SC
    refine wp_movm' (by rw [ea]; exact VG.Proof.MlKem.X86.P0_argIn hp.sc_lt hp.sp' hp.gwr) fun s₁ o₁ v₁ => WP.block_nil_iff.mpr ?_
    refine ⟨⟨by rw [o₁.gpr _ (by decide)], o₁.rd, o₁.wr, ?_, by rw [o₁.mem]; exact Frame.refl _ _⟩, o₁.mem⟩
    rw [v₁, ea]
    exact VG.Proof.MlKem.X86.P0_arg hp.E0_big hp.sc_lt hp.sp' (by rw [hp.fr16]; exact hp.stk_g.sub_left hp.frame_sub)
  ct := (lift (p := p) (ldsc_piece (Y := Y p) (lk := lk0) ldsc_tt)).ct

/-- The bytes of a buffer, after the leaf's push, as on entry. -/
theorem p0_keep {s₀ : State} (hp : TPre (Y p) s₀) {b : Buf} (hb : (Y p).ok b = true) :
    ∀ i < b.len, (P0 s₀).mem (b.addr s₀ + BitVec.ofNat 64 i) = s₀.mem (b.addr s₀ + BitVec.ofNat 64 i) := by
  obtain ⟨h₁, -, -⟩ := Lay.ok_iff.mp hb
  exact VG.Proof.MlKem.bytes_frame (VG.Proof.MlKem.X86.P0_mem hp.E0_big) (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact (((hp.stk_a _ h₁).sub_left hp.frame_sub).sub_right (Buf.sub hp hb)).symm)
    (by have := Buf.fit hp hb; omega_using [this])

/-- If `KEYS` is not 0, `scratch` holds `t̂₀` and `Â` on entry. -/
def KeysPre (p : Params) (s₀ : State) : Prop := Held p s₀ s₀.mem

theorem held_p0 {s₀ : State} (hp : TPre (Y p) s₀) (ps : PS p) (h : KeysPre p s₀) : Held p s₀ (P0 s₀).mem := by
  have fam : ∀ {b n : Nat} {f : Nat → Poly}, b + n ≤ nS p → Fam s₀ s₀.mem b n f → Fam s₀ (P0 s₀).mem b n f :=
    fun hb hf j hj => VG.Proof.MlDsa.Sign.polyIs_congr (p0_keep hp (slot_ok' ps (by omega_using [hb, hj]))) (hf j hj)
  exact ⟨(Mem.readW_congr fun i hi => p0_keep hp (sc_ok' ps (by decide) (by decide)) i hi).trans h.word, fun hk =>
    ⟨(h.held hk).1, fam (by simp only [nS, t0B]; omega_arith) (h.held hk).2.1,
      fam (by simp only [nS, aBase]; omega_arith) (h.held hk).2.2⟩⟩

/-- The branch on `KEYS`, which is nonzero as on entry. -/
theorem keysIte_piece {A B : State → State → Prop} (ps : PS p) {t e : Prog isa}
    (hA : ∀ s₀ s, TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s ∧ scw s₀ s oKEYS = keysW s₀)
    (ht : SP p (fun s₀ s₁ => (∃ s, A s₀ s ∧ Ctx (Y p) s₀ s₁ ∧ s₁.mem = s.mem) ∧ (keysW s₀ != 0) = true) B t)
    (he : SP p (fun s₀ s₁ => (∃ s, A s₀ s ∧ Ctx (Y p) s₀ s₁ ∧ s₁.mem = s.mem) ∧ (keysW s₀ != 0) = false) B e) :
    SP p A B (ifKeysElse t e) := by
  refine Piece.seq (B := fun s₀ s₁ => (∃ s, A s₀ s ∧ Ctx (Y p) s₀ s₁ ∧ s₁.mem = s.mem) ∧
    s₁.zf = some (!(keysW s₀ != 0))) (blk_piece (fun s₀ s hp ha => (hA s₀ s hp ha).1) (fun s₀ s hp ha => ?_) rfl) ?_
  · obtain ⟨h, hk⟩ := hA s₀ s hp ha
    refine wp_ldsc hp h (sc_ok' ps (by decide) (by decide)) fun s₁ o₁ v₁ => wp_test fun s₂ o₂ z₂ =>
      WP.block_nil_iff.mpr ?_
    have o := o₁.trans o₂
    refine ⟨⟨s, ha, h.only o (by simp) (by simp), o.mem⟩, ?_⟩
    rw [z₂, v₁, hk, BitVec.and_self]
    simp [bne]
  · refine Piece.ite (fun s₀ => keysW s₀ != 0) (fun s₀ s₁ hp ha => ?_) (fun s₀ s₀' _ _ hq => ?_)
      (ht.mono (fun _ _ _ h => ⟨h.1.1, h.2⟩) fun _ _ _ h => h)
      (he.mono (fun _ _ _ h => ⟨h.1.1, h.2⟩) fun _ _ _ h => h)
    · show s₁.zf.map (!·) = _
      rw [ha.2]; cases (keysW s₀ != 0) <;> rfl
    · exact keysB_eq hq

/-- With `ŝ₁` and `ŝ₂`. -/
abbrev DS (p : Params) (s₀ s : State) : Prop :=
  Ctx (Y p) s₀ s ∧ DKs p p.ℓ p.k 0 s₀ s.mem ∧ Held p s₀ s.mem

/-- `OK ← 1`, with `t̂₀` and `Â` from the caller. -/
theorem given_piece {F : PrimsOk P} (ps : PS p) :
    SP p (fun s₀ s => DS p s₀ s ∧ (keysW s₀ != 0) = true) (IC p F) (.block (st32 oOK 1)) := by
  refine blk_piece (fun _ _ _ h => h.1.1) (fun s₀ s hp h => ?_) rfl
  obtain ⟨⟨c, dk, hd⟩, hk⟩ := h
  rw [← List.append_nil (st32 oOK 1)]
  refine wp_st32 hp c (sc_ok ps (by decide) (by decide)) 1 fun s' c' fr v => WP.block_nil_iff.mpr ?_
  have hb : okB p F s₀ = true := by unfold okB; rw [hk, Bool.true_or]
  have dk' := dk.keep hp ps (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _) (by decide) fr (by ofsd)
  have hd' := (hd.keep hp ps (by decide) fr (by ofsd)).held (bne_iff_ne.mp hk)
  exact ⟨c', by rw [v, hb]; rfl, fun _ => ⟨hd'.1, hd'.2.2, dk'.f1, dk'.f2, hd'.2.1⟩, fun e => by rw [hb] at e; cases e⟩

/-- `t̂₀` decoded, and `Â` sampled, with `OK` whether every entry was. -/
theorem sampled_piece (F : PrimsOk P) (ps : PS p) :
    SP p (fun s₀ s => DS p s₀ s ∧ (keysW s₀ != 0) = false) (IC p F)
      (.seq (seqR (decT0 P p) 0 p.k) (.seq (.block (st32 oOK 1)) (Impl.MlDsa.X86.Sign.expandA P p))) := by
  refine (sp_pure (fun s₀ => (keysW s₀ != 0) = false) (Piece.seq (decT0s_piece F ps) (Piece.seq
    (B := fun s₀ s => Ctx (Y p) s₀ s ∧ scw s₀ s oOK = 1 ∧ DKs p p.ℓ p.k p.k s₀ s.mem)
    (blk_piece (fun _ _ _ h => h.1) (fun s₀ s hp h => ?_) rfl) (expandA_piece F ps)))).mono
    (fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩) fun s₀ s _ h => ?_
  · rw [← List.append_nil (st32 oOK 1)]
    exact wp_st32 hp h.1 (sc_ok ps (by decide) (by decide)) 1 fun s' c' fr v => WP.block_nil_iff.mpr
      ⟨c', v, h.2.keep hp ps (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide) fr (by ofsd)⟩
  · obtain ⟨ia, hk⟩ := h
    have hb : okB p F s₀ = okE p F.rejF s₀ (p.k * p.ℓ) := by unfold okB; rw [hk, Bool.false_or]
    refine ⟨ia.ctx, by rw [hb]; exact ia.ok, fun h => ?_, fun h => ia.bad (hb ▸ h)⟩
    rw [hb] at h
    exact ⟨fun e he => F.rejMax _ (okE_lt h he), ia.fam h, ia.dk.f1, ia.dk.f2, ia.dk.f0⟩

/-- `t̂₀` and `Â`: decoded and sampled, or as `scratch` holds them on entry. -/
theorem restKeys_piece (F : PrimsOk P) (ps : PS p) : SP p (DS p) (IC p F) (restKeys P p) := by
  have re : ∀ s₀ s₁ : State, (∃ s, DS p s₀ s ∧ Ctx (Y p) s₀ s₁ ∧ s₁.mem = s.mem) → DS p s₀ s₁ :=
    fun s₀ s₁ ⟨s, h, c, m⟩ => ⟨c, by rw [m]; exact h.2⟩
  unfold restKeys
  exact keysIte_piece ps (fun s₀ s hp h => ⟨h.1, h.2.2.word⟩)
    ((given_piece ps).mono (fun s₀ s _ h => ⟨re _ _ h.1, h.2⟩) fun _ _ _ h => h)
    ((sampled_piece F ps).mono (fun s₀ s _ h => ⟨re _ _ h.1, h.2⟩) fun _ _ _ h => h)

/-- The body of `vg_mldsa*_sign`. -/
theorem body_piece (F : PrimsOk P) (ps : PS p) :
    SP p (fun s₀ s => s = P0 s₀ ∧ KeysPre p s₀) (fun s₀ s => Ctx (Y p) s₀ s ∧ Done p s₀ s) (body P p) := by
  unfold body
  refine Piece.seq (sp_pure (KeysPre p) ldscM_piece) ?_
  refine Piece.seq ((decS1s_piece F ps).mono (fun s₀ s hp h => ⟨h.1.1, ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
    by rw [h.1.2]; exact held_p0 hp ps h.2⟩) fun _ _ _ h => h) ?_
  refine Piece.seq (decS2s_piece F ps) ?_
  refine Piece.seq (restKeys_piece F ps) ?_
  refine Piece.seq (B := fun s₀ s => Ctx (Y p) s₀ s ∧ Outcome (fun b => signMu p b (skOf p s₀) (muOf s₀) (rndOf s₀))
      (scw s₀ s oOK) (bytesAt s.mem (Buf.addr s₀ (bSig 0 p.sigLen)) p.sigLen))
    (okIte_piece (sc_ok' ps (by decide) (by decide)) (okB p F)
      (fun _ _ _ h => ⟨h.ctx, h.ok⟩) (fun _ _ _ _ hq => okB_eq ps hq)
      ((rest_piece F ps).mono (fun _ _ _ h => h) fun _ _ _ h => ⟨h.ctx, rest_outcome ps h⟩)
      (nil_piece fun s₀ s _ h => ?_)) ?_
  · obtain ⟨⟨s', ia, c, m⟩, hb⟩ := h
    refine ⟨c, .inr ⟨by rw [scw, m, ← scw, ia.ok, hb]; rfl, signMu_min_A (ia.bad hb)⟩⟩
  refine blk_piece (fun _ _ _ h => h.1) (fun s₀ s hp h => wp_ldsc hp h.1 (sc_ok' ps (by decide) (by decide))
    fun s' o' v' => WP.block_nil_iff.mpr ⟨h.1.only o' (by simp) (by simp), ?_⟩) rfl
  unfold Done
  rw [v', o'.mem]
  exact h.2

end VG.Proof.MlDsa.X86.Sign

end

end

/-! ### `MlDsa.X86.Sign.Top`, which only this module used -/

section

/-!
# ML-DSA signing on x86 (32-bit): `vg_mldsa{44,65,87}_sign`

The body in the leaf's frame (`piece`), and `Verified` against `signContract`
(`verified`), for any implementations of the primitives that `PrimsOk` says
are verified, and any of the three parameter sets.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sign

open VG VG.X86
open VG.Impl.MlKem.X86 (Buf)
open VG.Impl.MlDsa.X86.Sign
open VG.Proof.MlKem.X86 (Piece P0 LeafPost satState)
open VG.Proof.MlKem.X86.Top
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

variable {p : Params} {P : Prims}

/-- A piece whose precondition on the initial state is part of `Pre`. -/
theorem pre_pure {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) B c) :
    Piece (fun s => Pre s ∧ φ s) Pub A B c where
  wp s₀ s h₀ ha := h.wp s₀ s h₀.1 ⟨ha, h₀.2⟩
  ct s₀ s₀' h₀ h₀' hq := (h.ct s₀ s₀' h₀.1 h₀'.1 hq).mono (fun _ _ ⟨a, a'⟩ => ⟨⟨a, h₀.2⟩, ⟨a', h₀'.2⟩⟩)
    fun _ _ h => h

/-- The runs' precondition: the layout, and `KEYS`. -/
abbrev KPre (p : Params) (s₀ : State) : Prop := TPre (Y p) s₀ ∧ KeysPre p s₀

/-- `vg_mldsa*_sign_core`, a leaf around `body`. -/
theorem piece (F : PrimsOk P) (ps : PS p) (hsp : NoSp (body P p)) :
    Piece (KPre p) (SPub p) (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (Done p s₀) s₀ s') (sign P p) := by
  have hb := pre_pure (KeysPre p) (body_piece F ps)
  exact Piece.leaf (W (Y p)) hsp (fun _ hp => ⟨hp.1.E0_big, by have := hp.1.sp'; omega_using [this]⟩) (fun _ hp => hp.1.hW)
    (fun _ _ _ _ hq => hq.1.1) (hb.mono (fun _ _ _ h => h) fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h.2⟩)

/-- `KEYS` as the contract says it. -/
theorem keysW_eq (ps : PS p) {s₀ : State} (hp : TPre (Y p) s₀) :
    keysW s₀ = keysWord s₀.mem ((arg s₀ 4).setWidth 64) := by
  unfold keysW keysWord
  rw [Buf.addr_eq hp (sc_ok' ps (by decide) (by decide))]

theorem slot_addr (ps : PS p) {s₀ : State} (hp : TPre (Y p) s₀) {j : Nat} (hj : j < nS p) :
    Buf.addr s₀ (pS j) = (arg s₀ 4).setWidth 64 + BitVec.ofNat 64 (oP j) :=
  Buf.addr_eq hp (slot_ok' ps hj)

/-- The contract's precondition on `KEYS`, as the proof's. -/
theorem keysPre_of (ps : PS p) {s₀ : State} (hp : TPre (Y p) s₀)
    (h : keysWord s₀.mem ((arg s₀ 4).setWidth 64) = 0 ∨
      KeysIn p s₀.mem ((arg s₀ 4).setWidth 64) (bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.skLen)) :
    KeysPre p s₀ := by
  refine ⟨rfl, fun hk => ?_⟩
  rcases h with h | ⟨h0, A, hA⟩
  · exact absurd ((keysW_eq ps hp).trans h) hk
  have sk : skOf p s₀ = bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.skLen := by
    simp only [skOf, bSk, addr0]
  have ix : ∀ e < p.k * p.ℓ, e / p.ℓ < p.k ∧ e % p.ℓ < p.ℓ := fun e he => by
    have hl : 0 < p.ℓ := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; omega_using [he]
    exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr he, Nat.mod_lt _ hl⟩
  refine ⟨fun e he => ?_, fun j hj => ?_, fun e he => ?_⟩
  · obtain ⟨h₁, h₂⟩ := ix e he
    show (rejNTTPoly maxBounds.rejNTT (aSeed (rhoV (skOf p s₀)) _ _)).isSome = true
    rw [sk, (hA _ h₁ _ h₂).1]; rfl
  · have e := h0 j hj
    rw [VG.Proof.MlDsa.MatrixKey.secret_poly p _ hj, ← sk] at e
    rw [slot_addr ps hp (by simp only [nS, t0B]; omega_using [hj])]
    exact e
  · obtain ⟨h₁, h₂⟩ := ix e he
    have a := hA _ h₁ _ h₂
    rw [slot_addr ps hp (by simp only [nS, aBase]; omega_using [he])]
    have v : aVal p s₀ e = A (e / p.ℓ) (e % p.ℓ) := by
      show (rejNTTPoly maxBounds.rejNTT (aSeed (rhoV (skOf p s₀)) _ _)).getD zero = _
      rw [sk, a.1]; rfl
    rw [v]
    have e' := a.2
    rw [Nat.div_add_mod] at e'
    exact e'

theorem core_pub_of (ps : PS p) {s₀ s₀' : State} (hp : TPre (Y p) s₀) (hp' : TPre (Y p) s₀')
    (h : (signCoreContract p X86.abi 96).pub s₀ s₀') : SPub p s₀ s₀' := by
  sig_pub [signCoreContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, e₂, a0, a1, a2, a3, a4⟩ := h
  simp only [List.cons.injEq] at e₂
  refine ⟨⟨e₁, fun i hi => ?_, ?_⟩, ?_⟩
  · rw [Y_n] at hi
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega_using [hi]
    exacts [a0, a1, a2, a3, a4]
  · have e := e₂.1
    simp only [keysOf, keysW_eq ps hp, keysW_eq ps hp']
    by_cases h₁ : keysWord s₀.mem ((arg s₀ 4).setWidth 64) = 0 <;>
      by_cases h₂ : keysWord s₀'.mem ((arg s₀' 4).setWidth 64) = 0 <;>
      simp only [h₁, h₂, ↓reduceIte] at e ⊢ <;> cases e
  · simp only [skOf, muOf, rndOf, bSk, bMu, bRnd, addr0]
    exact e₂.2

/-- Memory with the arguments `0`, `0x2000`, `0x3000`, `0x8000` and `0x10000` at `0x5004`. -/
def satMem : Mem := fun a =>
  if a = 0x5009 then 0x20 else if a = 0x500d then 0x30 else if a = 0x5011 then 0x80 else if a = 0x5016 then 1 else 0

theorem sat (h3 : Ok3 p) : ∃ s, (signCoreContract p X86.abi 96).pre s := by
  rcases h3 with rfl | rfl | rfl
  · refine ⟨satState satMem [⟨0, 2560⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 2420⟩, ⟨0x10000, 63488⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [signCoreContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
      sig_and_intros
      all_goals first
        | trivial
        | exact Or.inl (by decide +kernel)
        | decide +kernel
  · refine ⟨satState satMem [⟨0, 4032⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 3309⟩, ⟨0x10000, 89088⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [signCoreContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
      sig_and_intros
      all_goals first
        | trivial
        | exact Or.inl (by decide +kernel)
        | decide +kernel
  · refine ⟨satState satMem [⟨0, 4896⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, 4627⟩, ⟨0x10000, 130048⟩, ⟨0x5004, 20⟩], ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [signCoreContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
      sig_and_intros
      all_goals first
        | trivial
        | exact Or.inl (by decide +kernel)
        | decide +kernel

/-- `vg_mldsa{44,65,87}_sign_core`, with the primitives `P`, is verified against `signCoreContract`. -/
theorem verified (F : PrimsOk P) (h3 : Ok3 p) (hsp : NoSp (body P p)) :
    Verified X86.target (sign P p) (signCoreContract p X86.abi 96) := by
  have ps := PS.of h3
  refine Piece.verified (((piece F ps hsp).pre_mono
    (fun _ h => ⟨(core_pre_of h).1, keysPre_of ps (core_pre_of h).1 (core_pre_of h).2⟩)
    fun _ _ h h' hq => core_pub_of ps (core_pre_of h).1 (core_pre_of h').1 hq).mono
    (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) (sat h3)
  obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [signCoreContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  obtain hok : (Y p).ok ⟨3, 0, p.sigLen⟩ = true := by ofs
  rw [sw32, hax, argKeep (core_pre_of h₀).1 hm (k := 3) (l := p.sigLen) hok]
  unfold Done at hd
  simp only [skOf, muOf, rndOf, bSk, bMu, bRnd, bSig, addr0] at hd
  exact hd

end VG.Proof.MlDsa.X86.Sign

end

end

/-!
# ML-DSA signing on x86 (32-bit): verified

`vg_mldsa{44,65,87}_sign_core` (`sign prims p`) with the x86 primitives, verified
against `signCoreContract` (`verified`, with `prims_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sign

open VG VG.X86
open VG.Impl.MlDsa.X86.Sign
open VG.Spec.MlDsa

/-- The body of `vg_mldsa44_sign_core` never writes `esp`: the one evaluation
of its code, which its callers take (`NoSp.leaf`, `SignEntry.signEntry_nosp`). -/
theorem body44_nosp : NoSp (body prims mlDsa44) := NoSp.of_all (by lit_decide)

theorem signCore44_verified : Verified X86.target (sign prims mlDsa44) (signCoreContract mlDsa44 X86.abi 96) :=
  verified prims_ok (.inl rfl) body44_nosp

/-- The body of `vg_mldsa65_sign_core` never writes `esp`: the one evaluation
of its code, which its callers take (`NoSp.leaf`, `SignEntry.signEntry_nosp`). -/
theorem body65_nosp : NoSp (body prims mlDsa65) := NoSp.of_all (by lit_decide)

theorem signCore65_verified : Verified X86.target (sign prims mlDsa65) (signCoreContract mlDsa65 X86.abi 96) :=
  verified prims_ok (.inr (.inl rfl)) body65_nosp

/-- The body of `vg_mldsa87_sign_core` never writes `esp`: the one evaluation
of its code, which its callers take (`NoSp.leaf`, `SignEntry.signEntry_nosp`). -/
theorem body87_nosp : NoSp (body prims mlDsa87) := NoSp.of_all (by lit_decide)

theorem signCore87_verified : Verified X86.target (sign prims mlDsa87) (signCoreContract mlDsa87 X86.abi 96) :=
  verified prims_ok (.inr (.inr rfl)) body87_nosp

end VG.Proof.MlDsa.X86.Sign
