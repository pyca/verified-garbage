module

public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Glue
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Keccak
public import VerifiedGarbage.Proof.MlDsa.FusedInverseContract
public import VerifiedGarbage.Proof.MlDsa.HintT0
public import VerifiedGarbage.Proof.MlDsa.W1Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksLanes
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.BallCT
import VerifiedGarbage.Proof.MlDsa.Arith.DotSum
public import VerifiedGarbage.Proof.MlDsa.Sparse
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Tables
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
public import VerifiedGarbage.Spec.Zeroize.Contract
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-DSA signing on x86-64: the primitives it calls

What the proofs need of the implementations of the primitives (`PrimsOk`):
each is verified against its shared contract (`Proof/MlDsa/Contract.lean`) for a
stack that fits in the `D` bytes the function gives its calls (`Callee`); and,
of the samplers whose result the function branches on, that the result is
public in their own runs (`RetPub`) and that they succeed only when the
algorithm finishes within `maxBounds`, the bounds the leakage of signing is
stated for.

For each call of an arithmetic primitive: what it does (`…At_ok`), and that
two runs in the same layout leak the same (`…At_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG.Proof.MlDsa.Arith.Representation

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa.X86_64.Arith.Small (TableForm)

/-- The callees of the words above the return address are the variant's
(`slotNames`), but for the dot product (slot 2), the samplers of `y` (slot 4) and of the challenge (slot 15),
and the unpacking of a small table (slot 16), whose names depend on the parameter set. -/
def SlotsOk (P : Prims) (SL : List String) : Prop :=
  ∀ i, i ≠ 2 → i ≠ 4 → i ≠ 15 → i ≠ 16 → P.viaSlots = true → SL[i]? = (slotNames P 0)[i]?

section
variable {P : Prims} {SL : List String} (h : SlotsOk P SL)
include h

theorem SlotsOk.nttFrom : P.viaSlots = true → SL[0]? = some ("vg_mldsa_ntt_from" ++ P.nsfx) :=
  fun hv => (h 0 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.invNtt : P.viaSlots = true → SL[1]? = some ((if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.nsfx) :=
  fun hv => (h 1 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.rej8 : P.viaSlots = true → SL[3]? = some ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) :=
  fun hv => (h 3 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.highPack : P.viaSlots = true → SL[5]? = some ("vg_mldsa_high_pack" ++ P.nsfx) :=
  fun hv => (h 5 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.lowBits : P.viaSlots = true → SL[6]? = some ("vg_mldsa_low_bits" ++ P.nsfx) :=
  fun hv => (h 6 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.zero : P.viaSlots = true → SL[18]? = some P.zeroName :=
  fun hv => (h 18 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.normLt : P.viaSlots = true → SL[7]? = some ("vg_mldsa_norm_lt" ++ P.nsfx) :=
  fun hv => (h 7 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.hintT0 : P.viaSlots = true → SL[8]? = some ("vg_mldsa_hint_t0" ++ P.nsfx) :=
  fun hv => (h 8 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.addWin : P.viaSlots = true → SL[9]? = some ("vg_mldsa_add_windows" ++ P.nsfx) :=
  fun hv => (h 9 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.bitUnpack : P.viaSlots = true → SL[10]? = some ("vg_mldsa_bit_unpack" ++ P.nsfx) :=
  fun hv => (h 10 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.bitPack : P.viaSlots = true → SL[11]? = some ("vg_mldsa_bit_pack" ++ P.asfx) :=
  fun hv => (h 11 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.absorb : P.viaSlots = true → SL[12]? = some ("vg_keccak_absorb_scratch" ++ P.ksfx) :=
  fun hv => (h 12 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.pad : P.viaSlots = true → SL[13]? = some ("vg_keccak_pad_scratch" ++ P.ksfx) :=
  fun hv => (h 13 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.squeeze : P.viaSlots = true → SL[14]? = some ("vg_keccak_squeeze_scratch" ++ P.ksfx) :=
  fun hv => (h 14 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

theorem SlotsOk.windows : P.viaSlots = true → SL[17]? = some P.tables.windows :=
  fun hv => (h 17 (by decide) (by decide) (by decide) (by decide) hv).trans rfl

end

/-- The callee of slot 2 is the dot product of the parameter set's `ℓ`, that of slot 16 the small table of its `η`, and
that of slot 4 its sampler of `y`, which `aheadSL` tells apart from the others if it samples masks ahead, and that of slot 15
its sampler of the challenge, which `ballSL` tells apart if it starts from the state that the sampler of `y` of ML-DSA-65 left. -/
def DotSl (P : Prims) (p : Spec.MlDsa.Params) (SL : List String) : Prop :=
  (P.viaSlots = true → SL[2]? = some (dotName p.ℓ ++ P.nsfx) ∧
    SL[4]? = some (P.orAhead p.ℓ (maskName p.ℓ) (P.mask p.ℓ)).1 ∧ SL[16]? = some (smallTableName p.η ++ P.nsfx) ∧
    SL[15]? = some (P.ballFn p.ℓ).1) ∧ (P.ahead p.ℓ).isSome = aheadSL SL ∧ (P.ballOf p.ℓ).isSome = ballSL SL ∧
  ((P.ballOf p.ℓ).isSome = true → (P.ahead p.ℓ).isSome = true ∧ p.ℓ = 5 ∧ cLen p = 48)

theorem DotSl.dot {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) :
    P.viaSlots = true → SL[2]? = some (dotName p.ℓ ++ P.nsfx) := fun hv => (h.1 hv).1

theorem DotSl.tab {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) :
    P.viaSlots = true → SL[16]? = some (smallTableName p.η ++ P.nsfx) := fun hv => (h.1 hv).2.2.1

theorem DotSl.ball {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) :
    P.viaSlots = true → SL[15]? = some (P.ballFn p.ℓ).1 := fun hv => (h.1 hv).2.2.2

/-- The sampler of the challenge starts from a state only where that of `y` leaves it. -/
theorem DotSl.ofState {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) (hb : ballSL SL = true) :
    (P.ballOf p.ℓ).isSome = true ∧ aheadSL SL = true ∧ p.ℓ = 5 ∧ cLen p = 48 :=
  have hb := h.2.2.1.trans hb
  ⟨hb, h.2.1.symm.trans (h.2.2.2 hb).1, (h.2.2.2 hb).2⟩

theorem DotSl.off {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) (ha : P.ahead p.ℓ = none) :
    aheadSL SL = false := by
  rw [← h.2.1, ha]; rfl

theorem DotSl.mask4 {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) (hl : p.ℓ % 4 ≠ 3) :
    P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4).1 := fun hv => by
  rw [(h.1 hv).2.1, maskName, Prims.mask, ite_eq_right hl, ite_eq_right hl]

theorem DotSl.mask8 {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) (hl : p.ℓ % 4 = 3) :
    P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly8" P.expandMask8).1 := fun hv => by
  rw [(h.1 hv).2.1, maskName, Prims.mask, ite_eq_left hl, ite_eq_left hl]

/-- A variant that samples no masks ahead calls the function it names. -/
theorem orAhead_none {P : Prims} {ℓ : Nat} (h : P.ahead ℓ = none) (n : String) (c : Prog isa) :
    P.orAhead ℓ n c = (n ++ P.sfx, c) := by
  rw [Prims.orAhead, h]

theorem orAhead_some {P : Prims} {ℓ : Nat} {a : Prog isa} (h : P.ahead ℓ = some a) (n : String) (c : Prog isa) :
    P.orAhead ℓ n c = (aheadFn ℓ ++ P.sfx, a) := by
  rw [Prims.orAhead, h]

theorem aheadName_append {a : String} (b : String) (ha : 9 < a.toList.length) : aheadName (a ++ b) = aheadName a := by
  unfold aheadName
  rw [String.toList_append, List.getD_eq_getElem?_getD, List.getElem?_append_left ha, ← List.getD_eq_getElem?_getD]

/-- The name of slot 4 tells whether the variant samples masks ahead. -/
theorem aheadName_orAhead (P : Prims) (ℓ : Nat) :
    aheadName (P.orAhead ℓ (maskName ℓ) (P.mask ℓ)).1 = (P.ahead ℓ).isSome := by
  cases h : P.ahead ℓ with
  | none =>
    rw [orAhead_none h]
    unfold maskName
    split
    · exact (aheadName_append _ (by decide)).trans (by decide)
    · exact (aheadName_append _ (by decide)).trans (by decide)
  | some a =>
    rw [orAhead_some h, Option.isSome_some]
    unfold aheadFn
    split
    · exact (aheadName_append _ (by decide)).trans (by decide)
    split
    · exact (aheadName_append _ (by decide)).trans (by decide)
    · exact (aheadName_append _ (by decide)).trans (by decide)

/-- The name of slot 15 tells whether the variant samples the challenge from a state. -/
theorem ballName_ballFn (P : Prims) (ℓ : Nat) : ballName (P.ballFn ℓ).1 = (P.ballOf ℓ).isSome := by
  have e : ∀ {a : String} (b : String), 9 < a.toList.length → ballName (a ++ b) = ballName a := fun b ha => by
    unfold ballName
    rw [String.toList_append, List.getD_eq_getElem?_getD, List.getElem?_append_left ha, ← List.getD_eq_getElem?_getD]
  unfold Prims.ballFn
  cases P.ballOf ℓ with
  | none => exact (e _ (by decide)).trans (by decide)
  | some a => exact (e _ (by decide)).trans (show _ = true by decide)

/-- The form of the small tables of the variant whose callees are `SL`, from the name of the function that writes the
windows of a challenge. -/
def tabSL (SL : List String) : TableForm := if SL[17]? = some TableForm.half.windows then .half else .byte

/-- What the proofs need of the implementations `P` of the primitives, with
`D` bytes of stack for each call. -/
structure PrimsOk (P : Prims) (D : Nat) (SL : List String) where
  nttFrom : Callee (fun S => Arith.Representation.nttFromContract P.montgomery X86_64.abi S) D P.nttFrom
  invNtt : Callee (fun S => Arith.Representation.inverseContract P.montgomery X86_64.abi S) D P.invNtt
  ball : ∀ ℓ, Callee (fun S => Sample.ballContract (P.ballOf ℓ).isSome S) D (P.ballFn ℓ).2
  highPack : Callee (fun S => w1HighContract X86_64.abi S) D P.highPack
  lowBits : Callee (fun S => lowBitsContract X86_64.abi S) D P.lowBits
  normLt : Callee (fun S => normLtContract X86_64.abi S) D P.normLt
  hintT0 : Callee (fun S => HintT0.hintContract X86_64.abi S) D P.hintT0
  bitPack : Callee (fun S => bitPackContract X86_64.abi S) D P.bitPack
  bitUnpack : Callee (fun S => bitUnpackContract X86_64.abi S) D P.bitUnpack
  hintBitPack : Callee (fun S => hintBitPackContract X86_64.abi S) D P.hintBitPack
  rej8 : Callee (fun S => rejNTT8Contract X86_64.abi S) D P.rej8
  expandMask4 : Callee (fun S => expandMask4Contract X86_64.abi S) D P.expandMask4
  expandMask8 : Callee (fun S => expandMask8Contract X86_64.abi S) D P.expandMask8
  ahead : ∀ ℓ c, P.ahead ℓ = some c → Callee (fun _ => Sample.Lanes.aheadKOf (P.ballOf ℓ).isSome ℓ) D c
  dot : ∀ c, c = 4 ∨ c = 5 ∨ c = 7 → Callee (fun S => dotContract c P.montgomery X86_64.abi S) D (P.dot c)
  addWin : Callee (fun S => Half.addContract (tabSL SL) X86_64.abi S) D P.addWin
  windows : Callee (fun S => Half.winContract (tabSL SL) X86_64.abi S) D P.windows
  smallTable : ∀ η, η = 2 ∨ η = 4 → Callee (fun S => Half.tabContract (tabSL SL) η X86_64.abi S) D (P.smallTable η)
  /-- `vg_mldsa_rej_ntt_poly8`'s result depends only on its public data (its seeds). -/
  rej8Ret : RetPub (rejNTT8Contract X86_64.abi rej8.S) P.rej8
  /-- `vg_mldsa_rej_ntt_poly8` succeeds only if `RejNTTPoly` finishes within `maxBounds` on each seed. -/
  rej8Max : ∀ s t s', (rejNTT8Contract X86_64.abi rej8.S).pre s → Exec isa P.rej8 s t s' →
    (s'.gpr .rax).setWidth 32 = 1 → ∀ k < 8, (rejNTTPoly maxBounds.rejNTT (seed4 s.mem (s.gpr .rdi) k)).isSome
  /-- … and exactly when it finishes within 1008 bytes on each, so that what sampling `Â` leaves is a
  function of `ρ`. -/
  rej8Ex : ∀ s t s', (rejNTT8Contract X86_64.abi rej8.S).pre s → Exec isa P.rej8 s t s' →
    ((s'.gpr .rax).setWidth 32 = 1 ↔ ∀ k < 8, (rejNTTPoly 1008 (seed4 s.mem (s.gpr .rdi) k)).isSome)
  /-- The result of the challenge's sampler depends only on its public data (`c̃`). -/
  ballRet : ∀ ℓ, RetPub (Sample.ballContract (P.ballOf ℓ).isSome (ball ℓ).S) (P.ballFn ℓ).2
  /-- The challenge's sampler succeeds only if `SampleInBall` finishes within `maxBounds`. -/
  ballMax : ∀ ℓ s t s', (Sample.ballContract (P.ballOf ℓ).isSome (ball ℓ).S).pre s → Exec isa (P.ballFn ℓ).2 s t s' →
    (s'.gpr .rax).setWidth 32 = 1 →
    (sampleInBall ((s.gpr .rdx).setWidth 32).toNat maxBounds.ball (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat)).isSome
  /-- The wipe of `scratch` before returning. -/
  zero : Callee (fun S => Spec.Zeroize.zeroizeContract X86_64.abi S) D P.zero
  /-- `D` leaves room for the calls of the sponge functions. -/
  hD : 24 ≤ D
  hD' : D < 2 ^ 32
  /-- `SL` names the variant's callees. -/
  sl : SlotsOk P SL
  /-- The sponge functions are verified against their contracts: those over
  any implementation of Keccak-f[1600] (`SpongeOk.of_permutation`), or calls of
  them through a selector. -/
  keccak : Proof.MlKem.X86_64.SpongeOk P.absorb P.pad P.squeeze

/-- The sponge functions of `P`, which `SL` names. -/
theorem PrimsOk.kok {P : Prims} {D : Nat} {SL : List String} (hP : PrimsOk P D SL) : KOk P SL :=
  ⟨hP.keccak.absorb, hP.keccak.pad, hP.keccak.squeeze, hP.sl.absorb, hP.sl.pad, hP.sl.squeeze⟩

/-! ## The arguments of a call -/

theorem sw32_ofNat {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 32 (BitVec.ofNat 64 v)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [h]

theorem toNat64 {v : Nat} (h : v < 2 ^ 32) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat]; omega_using [h]

/-- The setting of a call from a state in a layout: the stack pointer and
memory as they were, and the layout. -/
structure At (D : Nat) (SL : List String) (rbs wbs : List (Reg × Nat)) (s s1 : State) : Prop where
  L : Lay D SL rbs wbs s
  mem : s1.mem = s.mem
  rsp : s1.gpr .rsp = s.gpr .rsp

theorem At.of {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)} {s s1 : State} (L : Lay D SL rbs wbs s) (hm : s1.mem = s.mem)
    (k : Keep argRegs s s1) : At D SL rbs wbs s s1 := ⟨L, hm, k.gpr (by decide)⟩

section
variable {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)} {s s1 : State} (A : At D SL rbs wbs s s1)
include A

theorem At.ret {p : Ptr} {l : Nat} (h : inB (rbs ++ wbs) p l = true) (hD : 8 ≤ D) :
    Region.Disjoint ⟨s1.gpr .rsp - 8, 8⟩ ⟨pa s p, l⟩ := by
  rw [A.rsp]; exact ce_ret (A.L.stkD h) hD A.L.dsm

theorem At.stk {S : Nat} (hS : S + 8 ≤ D) {p : Ptr} {l : Nat} (h : inB (rbs ++ wbs) p l = true) :
    (below (s1.gpr .rsp - 8) S).Disjoint ⟨pa s p, l⟩ := by
  rw [A.rsp]; exact ce_below (A.L.stkD h) hS A.L.dsm

theorem At.k1 {p : Ptr} {l : Nat} (h : inB (rbs ++ wbs) p l = true) :
    (below (s1.gpr .rsp) D).Disjoint ⟨pa s p, l⟩ := by
  rw [A.rsp]; exact A.L.stkD h

theorem At.poly {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hD : 8 ≤ D) :
    polyAt s1.callEntry.mem (pa s p) = polyAt s.mem (pa s p) := by
  rw [ce_polyAt s1 (A.k1 h) hD A.L.dsm, A.mem]

theorem At.red {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hD : 8 ≤ D) :
    Reduced s1.callEntry.mem (pa s p) ↔ Reduced s.mem (pa s p) := by
  rw [ce_reduced s1 (A.k1 h) hD A.L.dsm, A.mem]

theorem At.bytes {p : Ptr} {l : Nat} (h : inB (rbs ++ wbs) p l = true) (hD : 8 ≤ D) :
    bytesAt s1.callEntry.mem (pa s p) l = bytesAt s.mem (pa s p) l := by
  rw [ce_bytesAt s1 (A.L.nwp h |> fun h' => by omega_using [h']) (A.k1 h) hD A.L.dsm, A.mem]

theorem At.coeff {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hD : 8 ≤ D) {i : Nat} (hi : i < 256) :
    coeffAt s1.callEntry.mem (pa s p) i = coeffAt s.mem (pa s p) i := by
  rw [coeffAt_congr₂ (p := pa s p) (m := s.mem) (fun k hk => ?_) hi]
  rw [← A.mem]; exact ce_byte s1 (R := pR (pa s p)) (A.k1 h) hD A.L.dsm (show 1024 ≤ 2 ^ 64 by decide) hk

theorem At.hint {p : Ptr} {k : Nat} (h : inB (rbs ++ wbs) p (1024 * k) = true) (hD : 8 ≤ D) :
    hintAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p) k = hintAt s.mem (pa s p) k := by
  rw [hintAt_congr (m := s.mem) fun x hx => ?_]
  rw [← A.mem]
  exact ce_byte s1 (R := ⟨pa s p, 1024 * k⟩) (A.k1 h) hD A.L.dsm (show 1024 * k ≤ 2 ^ 64 by have := A.L.nwp h; omega_using [this]) hx

theorem At.coeffs {p : Ptr} {len : Nat} (h : inB (rbs ++ wbs) p (len * 4) = true) (hD : 8 ≤ D) :
    (List.range len).map (fun i => (coeffAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p) i).toNat) =
      (List.range len).map (fun i => (coeffAt s.mem (pa s p) i).toNat) := by
  rw [coeffs_congr (m := s.mem) fun x hx => ?_]
  rw [← A.mem]
  exact ce_byte s1 (R := ⟨pa s p, len * 4⟩) (A.k1 h) hD A.L.dsm (show len * 4 ≤ 2 ^ 64 by have := A.L.nwp h; omega_using [this])
    (show x < len * 4 by omega_using [hx])

theorem At.coeff' {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hD : 8 ≤ D) {i : Nat} (hi : i < 256) :
    coeffAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p) i = coeffAt s.mem (pa s p) i :=
  A.coeff h hD hi

theorem At.poly' {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hD : 8 ≤ D) :
    polyAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p) = polyAt s.mem (pa s p) :=
  A.poly h hD

theorem At.bytes' {p : Ptr} {l : Nat} (h : inB (rbs ++ wbs) p l = true) (hD : 8 ≤ D) :
    VG.Spec.Sha3.bytesAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p) l = bytesAt s.mem (pa s p) l :=
  A.bytes h hD

theorem At.red' {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hD : 8 ≤ D) (hr : Reduced s.mem (pa s p)) :
    Reduced (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p) :=
  (A.red h hD).mpr hr

theorem At.formOk {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hD : 8 ≤ D) {F : Form} (hF : F.Ok s.mem (pa s p)) :
    F.Ok (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p) :=
  F.ok_congr (fun _ hi => A.coeff' h hD hi) hF

theorem At.formVal {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hD : 8 ≤ D) (F : Form) :
    F.val (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p) = F.val s.mem (pa s p) :=
  F.val_congr fun _ hi => A.coeff' h hD hi

end

/-! ## `NTT⁻¹` in place -/

section
variable {P : Prims} {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)}

/-- What a call of an in-place transformation of `f` needs of the layout. -/
def ipChk (bs wbs : List (Reg × Nat)) (f : Ptr) : Bool :=
  inB wbs f 1024 && inB wbs (sc oPS) 1024 && inB bs f 1024 && inB bs (sc oPS) 1024 &&
    sepB bs f 1024 (sc oPS) 1024 && decide (f.1 ∈ bases) && decide (f.2 < 2 ^ 31)

theorem ipChk_spec {bs wbs : List (Reg × Nat)} {f : Ptr} (h : ipChk bs wbs f = true) :
    inB wbs f 1024 = true ∧ inB wbs (sc oPS) 1024 = true ∧ inB bs f 1024 = true ∧ inB bs (sc oPS) 1024 = true ∧
      sepB bs f 1024 (sc oPS) 1024 = true ∧ f.1 ∈ bases ∧ f.2 < 2 ^ 31 := by
  simp only [ipChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem ipPre {F G : Form} {t : Poly → Poly} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {f : Ptr}
    (hc : ipChk (rbs ++ wbs) wbs f = true) (hA : ArgsIn [.ptr f, .ptr (sc oPS)] s s1)
    (hr : F.Ok s.mem (pa s f)) :
    (transformContract F G X86_64.abi t S).pre (s1.callEntry.withRegions [] [pR (pa s f), pR (pa s (sc oPS))]) := by
  obtain ⟨_, _, i1, i2, d12, _, _⟩ := ipChk_spec hc
  obtain ⟨h1, h2⟩ := argsIn2 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [] [pR (pa s f), pR (pa s (sc oPS))]
  sig_pre [transformContract, inPlaceSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [h1, h2, Arg.val]
  refine ⟨hwf, trivial, A.L.disj d12, A.ret i1 hD, ?_, A.L.nwp i1, A.L.nwp i2, ?_⟩
  · refine Sig.conj_cons.mpr ⟨A.ret i2 hD, ?_⟩
    exact conj_stk [pR (pa s f), pR (pa s (sc oPS))] (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.stk hS i1, A.stk hS i2⟩)
  · exact A.formOk i1 hD hr

theorem ipAt_ok {F G : Form} {t : Poly → Poly} {v : Bool} {i : Nat} {n : String} {c : Prog isa}
    (C : Callee (fun S => transformContract F G X86_64.abi t S) D c) (hsl : v = true → SL[i]? = some n)
    {s : State} (L : Lay D SL rbs wbs s) {f : Ptr} (hc : ipChk (rbs ++ wbs) wbs f = true)
    (hr : F.Ok s.mem (pa s f)) :
    WP isa (callV v i n c [.ptr f, .ptr (sc oPS)]) s fun s' => PPostB D s s' [(f, 1024), (sc oPS, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ G.Is s'.mem (pa s f) (t (F.val s.mem (pa s f))) := by
  obtain ⟨w1, w2, i1, _, _, b1, o1⟩ := ipChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm (by simp [Arg.ok, b1, o1]; decide) L hsl
    (fun s1 hA hm k => ipPre C.hS (At.of L hm k) hc hA hr) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))
    (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨h1, _⟩ := argsIn2 hA
  sig_post [transformContract, inPlaceSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [h1, Arg.val, hm₂, ← State.callEntry_mem] at hq
  rw [show F.val s1.callEntry.mem (pa s f) = F.val s.mem (pa s f) from A.formVal i1 hD F] at hq
  exact hq

theorem ipAt_tr {F G : Form} {t : Poly → Poly} {v : Bool} {i : Nat} {n : String} {c : Prog isa}
    (C : Callee (fun S => transformContract F G X86_64.abi t S) D c) (hsl : v = true → SL[i]? = some n)
    {f : Ptr} (hc : ipChk (rbs ++ wbs) wbs f = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ F.Ok x.mem (pa x f) ∧ F.Ok y.mem (pa y f))
      (callV v i n c [.ptr f, .ptr (sc oPS)]) fun _ _ => True := by
  obtain ⟨w1, w2, i1, i2, _, b1, o1⟩ := ipChk_spec hc
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) (by simp [Arg.ok, b1, o1]; decide) (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, rx, ry⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, ipPre (F := F) (G := G) (t := t) C.hS (At.of R.lx hmx kx) hc hAx rx, ipPre (F := F) (G := G) (t := t) C.hS (At.of R.ly hmy ky) hc hAy ry, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2)),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
        by rw [ky.2.1, ky.2.2]; exact Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2)),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  sig_pub [Contract.mxFree, transformContract, inPlaceSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hy1, hy2, Arg.val, R.pa i1, R.pa i2,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## `NTT` from another polynomial -/

/-- What a call of `vg_mldsa_ntt_from` from `g` to `f` needs of the layout. -/
def fromChk (bs wbs : List (Reg × Nat)) (f g : Ptr) : Bool :=
  ipChk bs wbs f && inB bs g 1024 && sepB bs f 1024 g 1024 && sepB bs (sc oPS) 1024 g 1024 &&
    [Arg.ptr f, .ptr (sc oPS), .ptr g].all Arg.ok

theorem fromChk_spec {bs wbs : List (Reg × Nat)} {f g : Ptr} (h : fromChk bs wbs f g = true) :
    ipChk bs wbs f = true ∧ inB bs g 1024 = true ∧ sepB bs f 1024 g 1024 = true ∧ sepB bs (sc oPS) 1024 g 1024 = true ∧
      [Arg.ptr f, .ptr (sc oPS), .ptr g].all Arg.ok = true := by
  simp only [fromChk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem fromPre {mont : Bool} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {f g : Ptr}
    (hc : fromChk (rbs ++ wbs) wbs f g = true) (hA : ArgsIn [.ptr f, .ptr (sc oPS), .ptr g] s s1)
    (hr : Form.canonical.Ok s.mem (pa s g)) :
    (nttFromContract mont X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s g)] [pR (pa s f), pR (pa s (sc oPS))]) := by
  obtain ⟨hi, i3, d13, d23, _⟩ := fromChk_spec hc
  obtain ⟨_, _, i1, i2, d12, _, _⟩ := ipChk_spec hi
  obtain ⟨h1, h2, h3⟩ := argsIn3 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s g)] [pR (pa s f), pR (pa s (sc oPS))]
  sig_pre [nttFromContract, nttFromSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [h1, h2, h3, Arg.val]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.L.disj d23, A.ret i1 hD, A.ret i2 hD, ?_, A.L.nwp i1, A.L.nwp i2, A.L.nwp i3,
    A.formOk i3 hD hr⟩
  refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [pR (pa s f), pR (pa s (sc oPS)), pR (pa s g)] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩

theorem nttAt_ok (C : Callee (fun S => nttFromContract P.montgomery X86_64.abi S) D P.nttFrom)
    (hsl : P.viaSlots = true → SL[0]? = some ("vg_mldsa_ntt_from" ++ P.nsfx))
    {s : State} (L : Lay D SL rbs wbs s) {f g : Ptr} (hc : fromChk (rbs ++ wbs) wbs f g = true)
    (hr : Form.canonical.Ok s.mem (pa s g)) :
    WP isa (nttAt P f g) s fun s' => PPostB D s s' [(f, 1024), (sc oPS, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ (hat P.montgomery).Is s'.mem (pa s f) (Spec.MlDsa.ntt (Form.canonical.val s.mem (pa s g))) := by
  obtain ⟨hi, i3, _, _, ok⟩ := fromChk_spec hc
  obtain ⟨w1, w2, _, _, _, _, _⟩ := ipChk_spec hi
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hsl
    (fun s1 hA hm k => fromPre C.hS (At.of L hm k) hc hA hr)
    (Covers.append_left (L.cR i3) (Covers.right (Covers.cons (L.cW w1) (L.cW w2))))
    (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨h1, _, h3⟩ := argsIn3 hA
  sig_post [nttFromContract, nttFromSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [h1, h3, Arg.val, hm₂, ← State.callEntry_mem] at hq
  rw [show Form.canonical.val s1.callEntry.mem (pa s g) = Form.canonical.val s.mem (pa s g) from A.formVal i3 hD .canonical] at hq
  exact hq

theorem nttAt_tr (C : Callee (fun S => nttFromContract P.montgomery X86_64.abi S) D P.nttFrom)
    (hsl : P.viaSlots = true → SL[0]? = some ("vg_mldsa_ntt_from" ++ P.nsfx))
    {f g : Ptr} (hc : fromChk (rbs ++ wbs) wbs f g = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ Form.canonical.Ok x.mem (pa x g) ∧ Form.canonical.Ok y.mem (pa y g))
      (nttAt P f g) fun _ _ => True := by
  obtain ⟨hi, i3, _, _, ok⟩ := fromChk_spec hc
  obtain ⟨w1, w2, i1, i2, _, _, _⟩ := ipChk_spec hi
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) ok (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, rx, ry⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, fromPre (mont := P.montgomery) C.hS (At.of R.lx hmx kx) hc hAx rx, fromPre (mont := P.montgomery) C.hS (At.of R.ly hmy ky) hc hAy ry, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i3) (Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2))),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i3) (Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2))),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3⟩ := argsIn3 hAx
  obtain ⟨hy1, hy2, hy3⟩ := argsIn3 hAy
  sig_pub [Contract.mxFree, nttFromContract, nttFromSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hy1, hy2, hy3, Arg.val, R.pa i1, R.pa i2, R.pa i3,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## A row's sum of products -/

/-- Polynomial `j` of the family at `p`. -/
abbrev famP (p : Ptr) (j : Nat) : Ptr := (p.1, p.2 + 1024 * j)

theorem pa_famP (s : State) (p : Ptr) (j : Nat) : pa s (famP p j) = pa s p + BitVec.ofNat 64 (1024 * j) := by
  simp only [pa]; rw [VG.Offset.add_add]

/-- What a call of `vg_mldsa_dot{c}` on `h` and the families `f` and `g` needs of the layout. -/
def dotChk (bs wbs : List (Reg × Nat)) (h f g : Ptr) (c : Nat) : Bool :=
  inB wbs h 1024 && inB bs h 1024 && inB bs f (c * 256 * 4) && inB bs g (c * 256 * 4) &&
    sepB bs h 1024 f (c * 256 * 4) && sepB bs h 1024 g (c * 256 * 4) &&
    (List.range c).all (fun j => inB bs (famP f j) 1024 && inB bs (famP g j) 1024) &&
    [Arg.ptr h, .ptr f, .ptr g].all Arg.ok

theorem dotChk_spec {bs wbs : List (Reg × Nat)} {h f g : Ptr} {c : Nat} (hc : dotChk bs wbs h f g c = true) :
    inB wbs h 1024 = true ∧ inB bs h 1024 = true ∧ inB bs f (c * 256 * 4) = true ∧ inB bs g (c * 256 * 4) = true ∧
      sepB bs h 1024 f (c * 256 * 4) = true ∧ sepB bs h 1024 g (c * 256 * 4) = true ∧
      (∀ j < c, inB bs (famP f j) 1024 = true ∧ inB bs (famP g j) 1024 = true) ∧
      [Arg.ptr h, .ptr f, .ptr g].all Arg.ok = true := by
  simp only [dotChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, h6, fun j hj => ?_, h8⟩
  have := List.all_eq_true.mp h7 j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true] using this

theorem dotPre {c S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {h f g : Ptr}
    (hc : dotChk (rbs ++ wbs) wbs h f g c = true) (hA : ArgsIn [.ptr h, .ptr f, .ptr g] s s1)
    (rf : ∀ j < c, (row P.montgomery j).Ok s.mem (pa s (famP f j)))
    (rg : ∀ j < c, (hat P.montgomery).Ok s.mem (pa s (famP g j))) :
    (dotContract c P.montgomery X86_64.abi S).pre (s1.callEntry.withRegions [⟨pa s f, c * 256 * 4⟩, ⟨pa s g, c * 256 * 4⟩]
      [pR (pa s h)]) := by
  obtain ⟨_, i1, i3, i4, d1, d2, hfam, _⟩ := dotChk_spec hc
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp)
    [⟨pa s f, c * 256 * 4⟩, ⟨pa s g, c * 256 * 4⟩] [pR (pa s h)]
  sig_pre [dotContract, dotSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, Arg.val]
  refine ⟨hwf, trivial, trivial, A.L.disj d1, A.L.disj d2, A.ret i1 hD, A.ret i3 hD, ?_, A.L.nwp i1, A.L.nwp i3, A.L.nwp i4,
    fun j hj => by rw [← pa_famP]; exact A.formOk (hfam j hj).1 hD (rf j hj),
    fun j hj => by rw [← pa_famP]; exact A.formOk (hfam j hj).2 hD (rg j hj)⟩
  refine Sig.conj_cons.mpr ⟨A.ret i4 hD, conj_stk [pR (pa s h), ⟨pa s f, c * 256 * 4⟩, ⟨pa s g, c * 256 * 4⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i3, A.stk hS i4⟩


theorem dotAt_ok {P : Prims} {c : Nat} (C : Callee (fun S => dotContract c P.montgomery X86_64.abi S) D (P.dot c))
    (hsl : P.viaSlots = true → SL[2]? = some (dotName c ++ P.nsfx))
    {s : State} (L : Lay D SL rbs wbs s) {h f g : Ptr} (hc : dotChk (rbs ++ wbs) wbs h f g c = true)
    (rf : ∀ j < c, (row P.montgomery j).Ok s.mem (pa s (famP f j)))
    (rg : ∀ j < c, (hat P.montgomery).Ok s.mem (pa s (famP g j))) :
    WP isa (dotAt P c h f g) s fun s' => PPostB D s s' [(h, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      (sum P.montgomery).Is s'.mem (pa s h) (encode P.montgomery
        (dotNTT (fun j => (row P.montgomery j).val s.mem (pa s (famP f j)))
          (fun j => (hat P.montgomery).val s.mem (pa s (famP g j))) c)) := by
  obtain ⟨w1, i1, i3, i4, _, _, hfam, ok⟩ := dotChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hsl
    (fun s1 hA hm k => dotPre (P := P) C.hS (At.of L hm k) hc hA rf rg)
    (Covers.append_left (Covers.cons (L.cR i3) (L.cR i4)) (Covers.right (L.cW w1)))
    (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  sig_post [dotContract, dotSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, Arg.val, hm₂] at hq
  rw [VG.Proof.MlDsa.Arith.dotNTT_congr (fun j hj => by rw [← pa_famP, A.formVal (hfam j hj).1 hD])
    (fun j hj => by rw [← pa_famP, A.formVal (hfam j hj).2 hD])] at hq
  exact hq

theorem dotAt_tr {P : Prims} {c : Nat} (C : Callee (fun S => dotContract c P.montgomery X86_64.abi S) D (P.dot c))
    (hsl : P.viaSlots = true → SL[2]? = some (dotName c ++ P.nsfx))
    {h f g : Ptr} (hc : dotChk (rbs ++ wbs) wbs h f g c = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧
      ((∀ j < c, (row P.montgomery j).Ok x.mem (pa x (famP f j))) ∧
        ∀ j < c, (hat P.montgomery).Ok x.mem (pa x (famP g j))) ∧
      ((∀ j < c, (row P.montgomery j).Ok y.mem (pa y (famP f j))) ∧
        ∀ j < c, (hat P.montgomery).Ok y.mem (pa y (famP g j))))
      (dotAt P c h f g) fun _ _ => True := by
  obtain ⟨w1, i1, i3, i4, _, _, _, ok⟩ := dotChk_spec hc
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) ok (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, ⟨rfx, rgx⟩, ⟨rfy, rgy⟩⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, dotPre (P := P) C.hS (At.of R.lx hmx kx) hc hAx rfx rgx, dotPre (P := P) C.hS (At.of R.ly hmy ky) hc hAy rfy rgy, ?_,
        by rw [kx.2.1, kx.2.2]; exact (Covers.append_left (Covers.cons (R.lx.cR i3) (R.lx.cR i4))
          (Covers.right (R.lx.cW w1))),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact (Covers.append_left (Covers.cons (R.ly.cR i3) (R.ly.cR i4))
          (Covers.right (R.ly.cW w1))),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3⟩ := argsIn3 hAx
  obtain ⟨hy1, hy2, hy3⟩ := argsIn3 hAy
  sig_pub [Contract.mxFree, dotContract, dotSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hy1, hy2, hy3, Arg.val, R.pa i1, R.pa i3, R.pa i4,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## Products by the challenge -/

/-- The parameters of the products by the challenge. -/
def csParams (p : Params) : Bool :=
  decide (p.η = 2 ∨ p.η = 4) && decide (0 < p.τ ∧ p.τ ≤ 60 ∧ tabB p.η * p.τ ≤ 4096 ∧ p.τ * (2 * tabB p.η) ≤ 4096) &&
    Half.halfOk p.η p.τ

/-- The bytes at `WN` that a product by the challenge reads: the offsets of the windows, or everything to the end of what
makes up for tables of two coefficients in a byte. -/
def wnLen : TableForm → Nat
  | .byte => 244
  | .half => 3424

/-- What `csAt` on `f` and the table at `t` needs of the layout. -/
def csChk (p : Params) (bs wbs : List (Reg × Nat)) (neg : Bool) (f t : Ptr) : Bool :=
  inB wbs f 1024 && inB bs f 1024 && inB bs (sc oWN) 244 && inB bs (tabP neg t) 768 && inB bs t 1024 &&
    sepB bs f 1024 (sc oWN) 244 && sepB bs f 1024 (tabP neg t) 768 &&
    (inB bs (sc oWN) 3424 && inB bs (sc oPS) 2048 && sepB bs f 1024 (sc oWN) 3424) &&
    [Arg.ptr f, .ptr (sc oWN), .ptr (tabP neg t)].all Arg.ok && csParams p

/-- What `csAt` needs of the state: a polynomial at `f`, the windows of the
challenge `c`, and a table at `t`, with what makes up for it. -/
structure CsIn (T : TableForm) (p : Params) (c : IPoly) (f t : Ptr) (l : List Byte) (s : State) : Prop where
  red : Reduced s.mem (pa s f)
  win : WinAt s.mem (pa s (sc oWN)) c
  tab : Half.TabOf T s.mem (pa s t) p.η l
  ext : T = .half → Half.ExtAt s.mem (pa s (sc oPS)) p.η p.τ c

/-- The arguments of a call of `vg_mldsa_add_windows`. -/
abbrev csArgs (p : Params) (neg : Bool) (f t : Ptr) : List Arg :=
  [.ptr f, .ptr (sc oWN), .ptr (tabP neg t), .imm p.τ, .imm (tabGroup p neg), .imm (tabBias p * p.τ)]

theorem csChk_spec {p : Params} {bs wbs : List (Reg × Nat)} {neg : Bool} {f t : Ptr} (hc : csChk p bs wbs neg f t = true) :
    inB wbs f 1024 = true ∧ inB bs f 1024 = true ∧ inB bs (sc oWN) 244 = true ∧ inB bs (tabP neg t) 768 = true ∧
      inB bs t 1024 = true ∧ sepB bs f 1024 (sc oWN) 244 = true ∧ sepB bs f 1024 (tabP neg t) 768 = true ∧
      (inB bs (sc oWN) 3424 = true ∧ inB bs (sc oPS) 2048 = true ∧ sepB bs f 1024 (sc oWN) 3424 = true) ∧
      (csArgs p neg f t).all Arg.ok = true ∧ Half.halfOk p.η p.τ = true ∧
      (p.η = 2 ∨ p.η = 4) ∧ (0 < p.τ ∧ p.τ ≤ 60 ∧ tabB p.η * p.τ ≤ 4096 ∧ p.τ * (2 * tabB p.η) ≤ 4096) := by
  simp only [csChk, csParams, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ⟨hh1, hh2⟩, hh3⟩, h8⟩, h9, h10⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ⟨hh1, hh2, hh3⟩, ?_, h10, h9⟩
  have e : tabBias p = tabB p.η := rfl
  have hd := Nat.div_le_self 255 (2 * tabB p.η)
  simp only [csArgs, tabGroup, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h8 ⊢
  rw [e]
  exact ⟨h8.1, h8.2.1, h8.2.2, decide_eq_true (by omega_using [h9]),
    decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega_using [hd])), decide_eq_true (by omega_using [h9])⟩

theorem wnIn {bs : List (Reg × Nat)} {f : Ptr} (T : TableForm) (h : inB bs (sc oWN) 244 = true) (hd : sepB bs f 1024 (sc oWN) 244 = true)
    (hh : inB bs (sc oWN) 3424 = true ∧ inB bs (sc oPS) 2048 = true ∧ sepB bs f 1024 (sc oWN) 3424 = true) :
    inB bs (sc oWN) (wnLen T) = true ∧ sepB bs f 1024 (sc oWN) (wnLen T) = true := by
  cases T with
  | byte => exact ⟨h, hd⟩
  | half => exact ⟨hh.1, hh.2.2⟩

/-- The state a call of `vg_mldsa_add_windows` finds. -/
theorem csIn_call {T : TableForm} {p : Params} {s s1 : State} {neg : Bool} {f t : Ptr} {c : IPoly} {l : List Byte}
    (hc : csChk p (rbs ++ wbs) wbs neg f t = true) (hD : 8 ≤ D) (hC : Chal p.τ c) (A : At D SL rbs wbs s s1)
    (h : CsIn T p c f t l s) :
    Reduced (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s f) ∧
      WinAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s (sc oWN)) c ∧
      Half.TabOf T (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s t) p.η l ∧
      (T = .half → Half.ExtAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s (sc oWN) + BitVec.ofNat 64 1376) p.η p.τ c) := by
  obtain ⟨_, i1, i2, _, i4, _, _, hh, _, _, _, hp⟩ := csChk_spec hc
  refine ⟨A.red' i1 hD h.red, h.win.congr hC (by omega_using [hp]) (bytes_of_bytesAt (A.bytes' i2 hD)),
    h.tab.congr (bytes_of_bytesAt (A.bytes' i4 hD)), fun hT => ?_⟩
  rw [show pa s (sc oWN) + BitVec.ofNat 64 1376 = pa s (sc oPS) by simp only [pa]; rw [BitVec.add_assoc]; rfl]
  exact (h.ext hT).congr (bytes_of_bytesAt (A.bytes' hh.2.1 hD))

theorem pa_tabP (s : State) (neg : Bool) (t : Ptr) : pa s (tabP neg t) = bif neg then pa s t + 256 else pa s t := by
  simp only [pa]
  cases neg with
  | false => rfl
  | true => rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl

theorem pa_tabP' (s : State) (neg : Bool) (t : Ptr) : pa s (tabP neg t) = pa s t + BitVec.ofNat 64 (Half.negA neg) := by
  simp only [pa]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

/-- The immediates of a call of `vg_mldsa_add_windows`. -/
theorem csImm {p : Params} {neg : Bool} (hp : 0 < p.τ ∧ p.τ ≤ 60 ∧ tabB p.η * p.τ ≤ 4096 ∧ p.τ * (2 * tabB p.η) ≤ 4096) :
    (BitVec.ofNat 64 p.τ).toNat = p.τ ∧
      (BitVec.ofNat 64 (tabGroup p neg)).toNat = 255 / (2 * tabB p.η) - (bif neg then 1 else 0) ∧
      (BitVec.ofNat 64 (tabBias p * p.τ)).toNat = tabB p.η * p.τ := by
  have := Nat.div_le_self 255 (2 * tabB p.η)
  have e : tabBias p = tabB p.η := rfl
  unfold tabGroup
  rw [e]
  exact ⟨toNat64 (by omega_using [hp]), toNat64 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega_using [this])), toNat64 (by omega_using [hp])⟩

theorem csWin {p : Params} {s s1 : State} {neg : Bool} {f t : Ptr} {c : IPoly} {l : List Byte}
    (hc : csChk p (rbs ++ wbs) wbs neg f t = true) (hD : 8 ≤ D) (hC : Chal p.τ c) (A : At D SL rbs wbs s s1)
    (h : CsIn .byte p c f t l s) :
    WindowsPre (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s f) (pa s (sc oWN)) (pa s (tabP neg t))
      (BitVec.ofNat 64 p.τ).toNat (BitVec.ofNat 64 (tabGroup p neg)).toNat (BitVec.ofNat 64 (tabBias p * p.τ)).toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hη, hp⟩ := csChk_spec hc
  obtain ⟨r, w, t', _⟩ := csIn_call hc hD hC A h
  have hg : 0 < 255 / (2 * tabB p.η) - (bif neg then 1 else 0) ∧
      (255 / (2 * tabB p.η) - (bif neg then 1 else 0)) * (2 * tabB p.η) ≤ 255 := by
    rcases hη with e | e <;> rw [e] <;> cases neg <;> decide
  have hW := windowsPre hη r hC w t' (group := 255 / (2 * tabB p.η) - bif neg then 1 else 0) (by omega_using [hp, hg])
  obtain ⟨e1, e2, e3⟩ := csImm (neg := neg) hp
  rw [e1, e2, e3, pa_tabP]
  cases neg with
  | false => exact hW.1
  | true => exact hW.2

theorem csHalf {p : Params} {s s1 : State} {neg : Bool} {f t : Ptr} {c : IPoly} {l : List Byte}
    (hc : csChk p (rbs ++ wbs) wbs neg f t = true) (hD : 8 ≤ D) (hC : Chal p.τ c) (A : At D SL rbs wbs s s1)
    (h : CsIn .half p c f t l s) :
    Half.HalfPre (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s f) (pa s (sc oWN)) (pa s (tabP neg t))
      (BitVec.ofNat 64 p.τ).toNat (BitVec.ofNat 64 (tabGroup p neg)).toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ho, _, hp⟩ := csChk_spec hc
  obtain ⟨r, w, t', x⟩ := csIn_call hc hD hC A h
  obtain ⟨e1, e2, _⟩ := csImm (neg := neg) hp
  rw [e1, e2, pa_tabP']
  exact Half.halfPre ho r hC w (x rfl) t'

theorem csPre {T : TableForm} {p : Params} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {neg : Bool} {f t : Ptr}
    {c : IPoly} {l : List Byte} (hc : csChk p (rbs ++ wbs) wbs neg f t = true) (hA : ArgsIn (csArgs p neg f t) s s1)
    (hC : Chal p.τ c) (h : CsIn T p c f t l s) :
    (Half.addContract T X86_64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s (sc oWN), wnLen T⟩, ⟨pa s (tabP neg t), 768⟩] [pR (pa s f)]) := by
  obtain ⟨_, i1, i2, i3, _, d12, d13, hh, _⟩ := csChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hA
  have hD : 8 ≤ D := by omega_using [hS]
  cases T with
  | byte =>
    have hwf := ce_wfS (ws := [64, 64, 64, 64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp)
      [⟨pa s (sc oWN), 244⟩, ⟨pa s (tabP neg t), 768⟩] [pR (pa s f)]
    have hW := csWin hc hD hC A h
    change (addWindowsContract X86_64.abi S).pre (s1.callEntry.withRegions [⟨pa s (sc oWN), 244⟩, ⟨pa s (tabP neg t), 768⟩] [pR (pa s f)])
    sig_pre [addWindowsContract, addWindowsSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [e1, e2, e3, e4, e5, e6, Arg.val]
    refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.ret i1 hD, A.ret i2 hD, ?_, A.L.nwp i1, A.L.nwp i2,
      A.L.nwp i3, hW⟩
    refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [pR (pa s f), ⟨pa s (sc oWN), 244⟩, ⟨pa s (tabP neg t), 768⟩] ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩
  | half =>
    obtain ⟨i2, _, d12⟩ := hh
    have hwf := ce_wfS (ws := [64, 64, 64, 64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp)
      [⟨pa s (sc oWN), 3424⟩, ⟨pa s (tabP neg t), 768⟩] [pR (pa s f)]
    have hW := csHalf hc hD hC A h
    change (Half.addHalfContract X86_64.abi S).pre (s1.callEntry.withRegions [⟨pa s (sc oWN), 3424⟩, ⟨pa s (tabP neg t), 768⟩] [pR (pa s f)])
    sig_pre [Half.addHalfContract, Half.addHalfSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [e1, e2, e3, e4, e5, Arg.val]
    refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.ret i1 hD, A.ret i2 hD, ?_, A.L.nwp i1, A.L.nwp i2,
      A.L.nwp i3, hW⟩
    refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [pR (pa s f), ⟨pa s (sc oWN), 3424⟩, ⟨pa s (tabP neg t), 768⟩] ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩

theorem csAt_ok {P : Prims} {T : TableForm} {p : Params} (C : Callee (fun S => Half.addContract T X86_64.abi S) D P.addWin)
    (hS : SlotsOk P SL) {s : State} (L : Lay D SL rbs wbs s) {neg : Bool} {f t : Ptr} {c : IPoly} {l : List Byte} {F : Poly}
    (hc : csChk p (rbs ++ wbs) wbs neg f t = true) (hC : Chal p.τ c) (h : CsIn T p c f t l s) (hF : PolyIs s.mem (pa s f) F) :
    WP isa (csAt P p neg f t) s fun s' => PPostB D s s' [(f, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s f) ((bif neg then sub else add) F
        (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq (bitUnpack l p.η p.η)))))) := by
  obtain ⟨w1, i1, i2, i3, _, d12, _, hh, ok, ho, _, hp⟩ := csChk_spec hc
  have hsl := hS.addWin
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hsl
    (fun s1 hA hm k => csPre C.hS (At.of L hm k) hc hA hC h)
    (Covers.append_left (Covers.cons (L.cR (wnIn T i2 d12 hh).1) (L.cR i3)) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hA
  have h' := csIn_call hc hD hC A h
  obtain ⟨n1, n2, n3⟩ := csImm (neg := neg) hp
  have hF' : PolyIs (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s f) F := ⟨h'.1, (A.poly' i1 hD).trans hF.2⟩
  have hb : tabB p.η * p.τ ≤ q := Nat.le_trans hp.2.2.1 (by decide)
  cases T with
  | byte =>
    change (addWindowsContract X86_64.abi C.S).post _ s₂ at hq
    sig_post [addWindowsContract, addWindowsSig, X86_64.abi, VG.X86_64.argRegs] at hq
    simp only [e1, e2, e3, e4, e6, Arg.val, hm₂] at hq
    rw [n1, n3, pa_tabP] at hq
    cases neg with
    | false => exact add_windows hC h'.2.1 h'.2.2.1 hb hF' hq
    | true => exact sub_windows hC h'.2.1 h'.2.2.1 hb hF' hq
  | half =>
    change (Half.addHalfContract X86_64.abi C.S).post _ s₂ at hq
    sig_post [Half.addHalfContract, Half.addHalfSig, X86_64.abi, VG.X86_64.argRegs] at hq
    simp only [e1, e2, e3, e4, e5, Arg.val, hm₂] at hq
    rw [n1, n2, pa_tabP'] at hq
    exact Half.add_half ho hC h'.2.1 (h'.2.2.2 rfl) h'.2.2.1 hF' hq

theorem csAt_tr {P : Prims} {T : TableForm} {p : Params} (C : Callee (fun S => Half.addContract T X86_64.abi S) D P.addWin)
    (hS : SlotsOk P SL) {neg : Bool} {f t : Ptr} (hc : csChk p (rbs ++ wbs) wbs neg f t = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ ∃ c, Chal p.τ c ∧ (∃ l, CsIn T p c f t l x) ∧ ∃ l, CsIn T p c f t l y)
      (csAt P p neg f t) fun _ _ => True := by
  obtain ⟨w1, i1, i2, i3, _, d12, _, hh, ok, _, _, hp⟩ := csChk_spec hc
  have hsl := hS.addWin
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  have iw := (wnIn T i2 d12 hh).1
  refine callV_tr C.okMx (C.ctMx fun _ _ h => by cases T <;> exact h) ok (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, c, hC, ⟨_, hx⟩, ⟨_, hy⟩⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, csPre C.hS (At.of R.lx hmx kx) hc hAx hC hx, csPre C.hS (At.of R.ly hmy ky) hc hAy hC hy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (Covers.cons (R.lx.cR iw) (R.lx.cR i3)) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (Covers.cons (R.ly.cR iw) (R.ly.cR i3)) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := argsIn6 hAx
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := argsIn6 hAy
  have Ax := At.of R.lx hmx kx
  have Ay := At.of R.ly hmy ky
  have hl : bytesAt (x1.mem.writeW (x1.gpr .rsp - 8) (x1.unknowns 0)) (pa x (sc oWN)) (4 * p.τ) =
      bytesAt (y1.mem.writeW (y1.gpr .rsp - 8) (y1.unknowns 0)) (pa y (sc oWN)) (4 * p.τ) := by
    have hx' := (csIn_call hc hD hC Ax hx).2.1
    have hy' := (csIn_call hc hD hC Ay hy).2.1
    rw [R.pa i2] at hx' ⊢
    exact hx'.bytes hC (by omega_using [hp]) hy'
  cases T with
  | byte =>
    change (addWindowsContract X86_64.abi C.S).mxFree.pub _ _
    sig_pub [Contract.mxFree, addWindowsContract, addWindowsSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [hx1, hx2, hx3, hx4, hx5, hx6, hy1, hy2, hy3, hy4, hy5, hy6, Arg.val, toNat64 (show p.τ < 2 ^ 32 by omega_using [hp]), hl]
    simp only [R.pa i1, R.pa i2, R.pa i3, Ax.rsp, Ay.rsp, R.rsp, and_self]
  | half =>
    change (Half.addHalfContract X86_64.abi C.S).mxFree.pub _ _
    sig_pub [Contract.mxFree, Half.addHalfContract, Half.addHalfSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [hx1, hx2, hx3, hx4, hx5, hx6, hy1, hy2, hy3, hy4, hy5, hy6, Arg.val, toNat64 (show p.τ < 2 ^ 32 by omega_using [hp]), hl]
    simp only [R.pa i1, R.pa i2, R.pa i3, Ax.rsp, Ay.rsp, R.rsp, and_self]

/-! ## The challenge's windows -/

/-- What `windowsAt` writes. -/
abbrev winWs : List (Ptr × Nat) := [(sc oWN, 244), (sc oPS, 2048)]

/-- What a call of `vg_mldsa_windows` on `c`, whose coefficients `τ` are not 0, needs of the layout. -/
def winChk (bs wbs : List (Reg × Nat)) (c : Ptr) (τ k bias : Nat) : Bool :=
  inB wbs (sc oWN) 244 && inB bs (sc oWN) 244 && inB bs c 1024 && sepB bs c 1024 (sc oWN) 244 &&
    (inB wbs (sc oPS) 2048 && inB bs (sc oPS) 2048 && sepB bs c 1024 (sc oPS) 2048 && sepB bs (sc oWN) 244 (sc oPS) 2048) &&
    [Arg.ptr c, .ptr (sc oWN), .ptr (sc oPS)].all Arg.ok && decide (τ ≤ 60 ∧ k ≤ 7 ∧ bias ≤ 1000)

theorem winChk_spec {bs wbs : List (Reg × Nat)} {c : Ptr} {τ k bias : Nat} (hc : winChk bs wbs c τ k bias = true) :
    inB wbs (sc oWN) 244 = true ∧ inB bs (sc oWN) 244 = true ∧ inB bs c 1024 = true ∧ sepB bs c 1024 (sc oWN) 244 = true ∧
      (inB wbs (sc oPS) 2048 = true ∧ inB bs (sc oPS) 2048 = true ∧ sepB bs c 1024 (sc oPS) 2048 = true ∧
        sepB bs (sc oWN) 244 (sc oPS) 2048 = true) ∧
      [Arg.ptr c, .ptr (sc oWN), .ptr (sc oPS), .imm τ, .imm k, .imm bias].all Arg.ok = true ∧ (τ ≤ 60 ∧ k ≤ 7 ∧ bias ≤ 1000) := by
  simp only [winChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨g1, g2⟩, g3⟩, g4⟩, h5⟩, h6⟩ := hc
  refine ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4⟩, ?_, h6⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h5 ⊢
  exact ⟨h5.1, h5.2.1, h5.2.2, decide_eq_true (by omega_using [h6]), decide_eq_true (by omega_using [h6]), decide_eq_true (by omega_using [h6])⟩

/-- The regions a call of `vg_mldsa_windows` writes. -/
def winWr (T : TableForm) (s : State) : List Region :=
  match T with
  | .byte => [⟨pa s (sc oWN), 244⟩]
  | .half => [⟨pa s (sc oWN), 244⟩, ⟨pa s (sc oPS), 2048⟩]

theorem winWr_cW {T : TableForm} {s : State} (L : Lay D SL rbs wbs s) (h1 : inB wbs (sc oWN) 244 = true) (h2 : inB wbs (sc oPS) 2048 = true) :
    Covers (winWr T s) s.wr := by
  cases T with
  | byte => exact L.cW h1
  | half => exact Covers.cons (L.cW h1) (L.cW h2)

theorem winPre {T : TableForm} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {a : Ptr} {τ k bias : Nat} {c : IPoly}
    (hc : winChk (rbs ++ wbs) wbs a τ k bias = true)
    (hA : ArgsIn [.ptr a, .ptr (sc oWN), .ptr (sc oPS), .imm τ, .imm k, .imm bias] s s1)
    (hC : Chal τ c) (h : PolyIs s.mem (pa s a) (toRq c)) :
    (Half.winContract T X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s a)] (winWr T s)) := by
  obtain ⟨w1, i1, i2, d12, ⟨w3, i3, d13, d23⟩, ok, hτ, hk, hb⟩ := winChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hP : PolyIs (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s a) (toRq c) :=
    ⟨A.red' i2 hD h.1, (A.poly' i2 hD).trans h.2⟩
  cases T with
  | byte =>
    have hwf := ce_wfS (ws := [64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s a)] [⟨pa s (sc oWN), 244⟩]
    have hW := hC.at hτ hP
    change (windowsContract X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s a)] [⟨pa s (sc oWN), 244⟩])
    sig_pre [windowsContract, windowsSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [e1, e2, Arg.val]
    refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i2 hD, ?_, A.L.nwp i2, A.L.nwp i1, hW⟩
    refine Sig.conj_cons.mpr ⟨A.ret i1 hD, conj_stk [pR (pa s a), ⟨pa s (sc oWN), 244⟩] ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A.stk hS i2, A.stk hS i1⟩
  | half =>
    have hwf := ce_wfS (ws := [64, 64, 64, 64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s a)]
      [⟨pa s (sc oWN), 244⟩, ⟨pa s (sc oPS), 2048⟩]
    have hW := Half.cntPre_of hC hτ hP hk hb
    change (Half.windowsHalfContract X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s a)] [⟨pa s (sc oWN), 244⟩, ⟨pa s (sc oPS), 2048⟩])
    sig_pre [Half.windowsHalfContract, Half.windowsHalfSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [e1, e2, e3, e4, e5, e6, Arg.val, toNat64 (show τ < 2 ^ 32 by omega_using [hτ]), toNat64 (show k < 2 ^ 32 by omega_using [hk]),
      toNat64 (show bias < 2 ^ 32 by omega_using [hb])]
    refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.L.disj d23, A.ret i2 hD, A.ret i1 hD, ?_, A.L.nwp i2, A.L.nwp i1,
      A.L.nwp i3, hW⟩
    refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [pR (pa s a), ⟨pa s (sc oWN), 244⟩, ⟨pa s (sc oPS), 2048⟩] ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A.stk hS i2, A.stk hS i1, A.stk hS i3⟩

theorem winAt_ok {P : Prims} {T : TableForm} (C : Callee (fun S => Half.winContract T X86_64.abi S) D P.windows) (hS : SlotsOk P SL)
    {s : State} (L : Lay D SL rbs wbs s) {a : Ptr} {η τ k bias : Nat} {c : IPoly} (hc : winChk (rbs ++ wbs) wbs a τ k bias = true)
    (hk : k = Half.halfK η) (hb : bias = tabB η * τ) (hC : Chal τ c) (h : PolyIs s.mem (pa s a) (toRq c)) :
    WP isa (windowsAt P a τ k bias) s fun s' => PPostB D s s' winWs ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ WinAt s'.mem (pa s (sc oWN)) c ∧
        (T = .half → Half.ExtAt s'.mem (pa s (sc oPS)) η τ c) := by
  obtain ⟨w1, i1, i2, _, ⟨w3, _⟩, ok, hτ, hk', hb'⟩ := winChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hS.windows
    (fun s1 hA hm k => winPre C.hS (At.of L hm k) hc hA hC h)
    (Covers.append_left (L.cR i2) (Covers.right (winWr_cW L w1 w3))) (winWr_cW L w1 w3))
    fun s' ⟨hpost, hcs, s1, hA, hm, kp, s₂, hm₂, _, hq⟩ => ?_
  have A := At.of L hm kp
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hA
  have hP : PolyIs (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s a) (toRq c) :=
    ⟨A.red' i2 hD h.1, (A.poly' i2 hD).trans h.2⟩
  cases T with
  | byte =>
    refine ⟨⟨hpost.rd, hpost.wr, hpost.bs, hpost.rsp, hpost.frame.mono fun r hr => ?_, hpost.syms, hpost.wfr⟩, hcs, ?_, fun h => nomatch h⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rw [List.mem_singleton.mp hr]
        exact List.mem_cons_self
      · exact List.mem_append_right _ hr
    change (windowsContract X86_64.abi C.S).post _ s₂ at hq
    sig_post [windowsContract, windowsSig, X86_64.abi, VG.X86_64.argRegs] at hq
    simp only [e1, e2, Arg.val, hm₂] at hq
    exact winAt_of hP hq
  | half =>
    refine ⟨hpost, hcs, ?_⟩
    change (Half.windowsHalfContract X86_64.abi C.S).post _ s₂ at hq
    sig_post [Half.windowsHalfContract, Half.windowsHalfSig, X86_64.abi, VG.X86_64.argRegs] at hq
    simp only [e1, e2, e3, e5, e6, Arg.val, hm₂, toNat64 (show k < 2 ^ 32 by omega_using [hk']),
      toNat64 (show bias < 2 ^ 32 by omega_using [hb'])] at hq
    refine ⟨winAt_of hP hq.1, fun _ => ?_⟩
    subst hk hb
    exact Half.extAt_of hC hP hq.2

theorem winAt_tr {P : Prims} {T : TableForm} (C : Callee (fun S => Half.winContract T X86_64.abi S) D P.windows) (hS : SlotsOk P SL)
    {a : Ptr} {τ k bias : Nat} (hc : winChk (rbs ++ wbs) wbs a τ k bias = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ ∃ c, Chal τ c ∧ PolyIs x.mem (pa x a) (toRq c) ∧ PolyIs y.mem (pa y a) (toRq c))
      (windowsAt P a τ k bias) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, ⟨w3, i3, _⟩, ok, _⟩ := winChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine callV_tr C.okMx (C.ctMx fun _ _ h => by cases T <;> exact h) ok (fun _ _ h => h.1) hS.windows
    fun x y x1 y1 ⟨R, c, hC, hx, hy⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, winPre C.hS (At.of R.lx hmx kx) hc hAx hC hx, winPre C.hS (At.of R.ly hmy ky) hc hAy hC hy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i2) (Covers.right (winWr_cW R.lx w1 w3)),
        by rw [kx.2.2]; exact winWr_cW R.lx w1 w3,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i2) (Covers.right (winWr_cW R.ly w1 w3)),
        by rw [ky.2.2]; exact winWr_cW R.ly w1 w3,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := argsIn6 hAx
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := argsIn6 hAy
  have Ax := At.of R.lx hmx kx
  have Ay := At.of R.ly hmy ky
  have hl : bytesAt (x1.mem.writeW (x1.gpr .rsp - 8) (x1.unknowns 0)) (pa x a) 1024 =
      bytesAt (y1.mem.writeW (y1.gpr .rsp - 8) (y1.unknowns 0)) (pa y a) 1024 := by
    rw [Ax.bytes' i2 hD, Ay.bytes' i2 hD, R.pa i2]
    exact polyIs_bytes (R.pa i2 ▸ hx) hy
  cases T with
  | byte =>
    change (windowsContract X86_64.abi C.S).mxFree.pub _ _
    sig_pub [Contract.mxFree, windowsContract, windowsSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [hx1, hx2, hy1, hy2, Arg.val, hl]
    simp only [R.pa i1, R.pa i2, Ax.rsp, Ay.rsp, R.rsp, and_self]
  | half =>
    change (Half.windowsHalfContract X86_64.abi C.S).mxFree.pub _ _
    sig_pub [Contract.mxFree, Half.windowsHalfContract, Half.windowsHalfSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [hx1, hx2, hx3, hx4, hx5, hx6, hy1, hy2, hy3, hy4, hy5, hy6, Arg.val, hl]
    simp only [R.pa i1, R.pa i2, R.pa i3, Ax.rsp, Ay.rsp, R.rsp, and_self]

/-! ## The tables of small polynomials -/

/-- What a call of `vg_mldsa_small_table{η}` on `v` to `t` needs of the layout. -/
def tabChk (η : Nat) (bs wbs : List (Reg × Nat)) (v t : Ptr) : Bool :=
  inB wbs t 1024 && inB bs t 1024 && inB bs v (32 * bitlen (η + η)) && sepB bs v (32 * bitlen (η + η)) t 1024 &&
    [Arg.ptr v, .ptr t].all Arg.ok

theorem tabPre {T : TableForm} {S η : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {v t : Ptr}
    (hc : tabChk η (rbs ++ wbs) wbs v t = true) (hA : ArgsIn [.ptr v, .ptr t] s s1) :
    (Half.tabContract T η X86_64.abi S).pre (s1.callEntry.withRegions [⟨pa s v, 32 * bitlen (η + η)⟩] [pR (pa s t)]) := by
  have : (smallTableContract η X86_64.abi S).pre (s1.callEntry.withRegions [⟨pa s v, 32 * bitlen (η + η)⟩] [pR (pa s t)]) := by
    simp only [tabChk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, d12⟩, ok⟩ := hc
    obtain ⟨e1, e2⟩ := argsIn2 hA
    have hD : 8 ≤ D := by omega_using [hS]
    have hwf := ce_wfS (ws := [64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [⟨pa s v, 32 * bitlen (η + η)⟩] [pR (pa s t)]
    sig_pre [smallTableContract, smallTableSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [e1, e2, Arg.val]
    refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i2 hD, ?_, A.L.nwp i2, A.L.nwp i1⟩
    refine Sig.conj_cons.mpr ⟨A.ret i1 hD, conj_stk [⟨pa s v, 32 * bitlen (η + η)⟩, pR (pa s t)] ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A.stk hS i2, A.stk hS i1⟩
  cases T <;> exact this

theorem tabAt_ok {P : Prims} {T : TableForm} {η : Nat} (C : Callee (fun S => Half.tabContract T η X86_64.abi S) D (P.smallTable η))
    {s : State} (L : Lay D SL rbs wbs s) (hsl : P.viaSlots = true → SL[16]? = some (smallTableName η ++ P.nsfx))
    {v t : Ptr} (hc : tabChk η (rbs ++ wbs) wbs v t = true) :
    WP isa (smallTableAt P η v t) s fun s' => PPostB D s s' [(t, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      Half.TabOf T s'.mem (pa s t) η (bytesAt s.mem (pa s v) (32 * bitlen (η + η))) := by
  have hc' := hc
  simp only [tabChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, _⟩, ok⟩ := hc'
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hsl
    (fun s1 hA hm k => tabPre C.hS (At.of L hm k) hc hA)
    (Covers.append_left (L.cR i2) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2⟩ := argsIn2 hA
  cases T with
  | byte =>
    change (smallTableContract η X86_64.abi C.S).post _ s₂ at hq
    sig_post [smallTableContract, smallTableSig, X86_64.abi, VG.X86_64.argRegs] at hq
    simp only [e1, e2, Arg.val, hm₂, A.bytes' i2 hD] at hq
    exact hq
  | half =>
    change (Half.smallTableHalfContract η X86_64.abi C.S).post _ s₂ at hq
    sig_post [Half.smallTableHalfContract, smallTableSig, X86_64.abi, VG.X86_64.argRegs] at hq
    simp only [e1, e2, Arg.val, hm₂, A.bytes' i2 hD] at hq
    exact hq

theorem tabAt_tr {P : Prims} {T : TableForm} {η : Nat} (C : Callee (fun S => Half.tabContract T η X86_64.abi S) D (P.smallTable η))
    (hsl : P.viaSlots = true → SL[16]? = some (smallTableName η ++ P.nsfx)) {v t : Ptr} (hc : tabChk η (rbs ++ wbs) wbs v t = true) :
    RelCT isa (LRel D SL rbs wbs) (smallTableAt P η v t) fun _ _ => True := by
  have hc' := hc
  simp only [tabChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, _⟩, ok⟩ := hc'
  refine callV_tr C.okMx (C.ctMx fun _ _ h => by cases T <;> exact h) ok (fun _ _ h => h) hsl
    fun x y x1 y1 R ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, tabPre C.hS (At.of R.lx hmx kx) hc hAx, tabPre C.hS (At.of R.ly hmy ky) hc hAy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i2) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i2) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  cases T with
  | byte =>
    change (smallTableContract η X86_64.abi C.S).mxFree.pub _ _
    sig_pub [Contract.mxFree, smallTableContract, smallTableSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [hx1, hx2, hy1, hy2, Arg.val, R.pa i1, R.pa i2,
      (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]
  | half =>
    change (Half.smallTableHalfContract η X86_64.abi C.S).mxFree.pub _ _
    sig_pub [Contract.mxFree, Half.smallTableHalfContract, smallTableSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [hx1, hx2, hy1, hy2, Arg.val, R.pa i1, R.pa i2,
      (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

end

end VG.Proof.MlDsa.X86_64.Sign
