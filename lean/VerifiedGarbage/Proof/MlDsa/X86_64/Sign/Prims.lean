module

public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Glue
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Keccak
public import VerifiedGarbage.Proof.MlDsa.FusedInverseContract
public import VerifiedGarbage.Proof.MlDsa.W1Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksLanes
import VerifiedGarbage.Proof.MlDsa.Arith.DotSum
public import VerifiedGarbage.Proof.MlDsa.Sparse
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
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

/-- The callees of the words above the return address are the variant's
(`slotNames`), but for the dot product (slot 2) and the sampler of `y` (slot 7),
whose names depend on the parameter set. -/
def SlotsOk (P : Prims) (SL : List String) : Prop :=
  ∀ i, i ≠ 2 → i ≠ 7 → P.viaSlots = true → SL[i]? = (slotNames P 0)[i]?

section
variable {P : Prims} {SL : List String} (h : SlotsOk P SL)
include h

theorem SlotsOk.ntt : P.viaSlots = true → SL[0]? = some ("vg_mldsa_ntt" ++ P.nsfx) :=
  fun hv => (h 0 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.invNtt : P.viaSlots = true → SL[1]? = some ((if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.nsfx) :=
  fun hv => (h 1 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.mul : P.viaSlots = true → SL[3]? = some ((if P.montgomery then "vg_mldsa_montgomery_multiply_ntt" else "vg_mldsa_multiply_ntt") ++ P.nsfx) :=
  fun hv => (h 3 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.add : P.viaSlots = true → SL[4]? = some ("vg_mldsa_add" ++ P.nsfx) :=
  fun hv => (h 4 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.sub : P.viaSlots = true → SL[5]? = some ("vg_mldsa_sub" ++ P.nsfx) :=
  fun hv => (h 5 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.rej8 : P.viaSlots = true → SL[6]? = some ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) :=
  fun hv => (h 6 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.highPack : P.viaSlots = true → SL[8]? = some ("vg_mldsa_high_pack" ++ P.asfx) :=
  fun hv => (h 8 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.lowBits : P.viaSlots = true → SL[9]? = some ("vg_mldsa_low_bits" ++ P.nsfx) :=
  fun hv => (h 9 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.normLt : P.viaSlots = true → SL[10]? = some ("vg_mldsa_norm_lt" ++ P.nsfx) :=
  fun hv => (h 10 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.makeHint : P.viaSlots = true → SL[11]? = some ("vg_mldsa_make_hint" ++ P.nsfx) :=
  fun hv => (h 11 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.addWin : P.viaSlots = true → SL[12]? = some ("vg_mldsa_add_windows" ++ P.nsfx) :=
  fun hv => (h 12 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.bitUnpack : P.viaSlots = true → SL[13]? = some ("vg_mldsa_bit_unpack" ++ P.nsfx) :=
  fun hv => (h 13 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.bitPack : P.viaSlots = true → SL[14]? = some ("vg_mldsa_bit_pack" ++ P.asfx) :=
  fun hv => (h 14 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.absorb : P.viaSlots = true → SL[15]? = some ("vg_keccak_absorb_scratch" ++ P.ksfx) :=
  fun hv => (h 15 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.pad : P.viaSlots = true → SL[16]? = some ("vg_keccak_pad_scratch" ++ P.ksfx) :=
  fun hv => (h 16 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.squeeze : P.viaSlots = true → SL[17]? = some ("vg_keccak_squeeze_scratch" ++ P.ksfx) :=
  fun hv => (h 17 (by decide) (by decide) hv).trans rfl

theorem SlotsOk.ball : P.viaSlots = true → SL[18]? = some ("vg_mldsa_sample_in_ball" ++ P.ksfx) :=
  fun hv => (h 18 (by decide) (by decide) hv).trans rfl

end

/-- The callee of slot 2 is the dot product of the parameter set's `ℓ`, and that of slot 7 its sampler of
`y`, which `aheadSL` tells apart from the others if it samples masks ahead. -/
def DotSl (P : Prims) (p : Spec.MlDsa.Params) (SL : List String) : Prop :=
  (P.viaSlots = true → SL[2]? = some (dotName p.ℓ ++ P.nsfx) ∧
    SL[7]? = some (P.orAhead p.ℓ (maskName p.ℓ) (P.mask p.ℓ)).1) ∧ (P.ahead p.ℓ).isSome = aheadSL SL

theorem DotSl.dot {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) :
    P.viaSlots = true → SL[2]? = some (dotName p.ℓ ++ P.nsfx) := fun hv => (h.1 hv).1

theorem DotSl.off {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) (ha : P.ahead p.ℓ = none) :
    aheadSL SL = false := by
  rw [← h.2, ha]; rfl

theorem DotSl.mask4 {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) (hl : p.ℓ % 4 ≠ 3) :
    P.viaSlots = true → SL[7]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4).1 := fun hv => by
  rw [(h.1 hv).2, maskName, Prims.mask, ite_eq_right hl, ite_eq_right hl]

theorem DotSl.mask8 {P : Prims} {p : Spec.MlDsa.Params} {SL : List String} (h : DotSl P p SL) (hl : p.ℓ % 4 = 3) :
    P.viaSlots = true → SL[7]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly8" P.expandMask8).1 := fun hv => by
  rw [(h.1 hv).2, maskName, Prims.mask, ite_eq_left hl, ite_eq_left hl]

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

/-- The name of slot 7 tells whether the variant samples masks ahead. -/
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

/-- What the proofs need of the implementations `P` of the primitives, with
`D` bytes of stack for each call. -/
structure PrimsOk (P : Prims) (D : Nat) (SL : List String) where
  ntt : Callee (fun S => nttContract X86_64.abi S) D P.ntt
  invNtt : Callee (fun S => inverseContract P.montgomery X86_64.abi S) D P.invNtt
  mul : Callee (fun S => productContract P.montgomery X86_64.abi S) D P.mul
  add : Callee (fun S => addContract X86_64.abi S) D P.add
  sub : Callee (fun S => subContract X86_64.abi S) D P.sub
  ball : Callee (fun S => sampleInBallContract X86_64.abi S) D P.ball
  highPack : Callee (fun S => w1HighContract X86_64.abi S) D P.highPack
  lowBits : Callee (fun S => lowBitsContract X86_64.abi S) D P.lowBits
  normLt : Callee (fun S => normLtContract X86_64.abi S) D P.normLt
  makeHint : Callee (fun S => makeHintContract X86_64.abi S) D P.makeHint
  bitPack : Callee (fun S => bitPackContract X86_64.abi S) D P.bitPack
  bitUnpack : Callee (fun S => bitUnpackContract X86_64.abi S) D P.bitUnpack
  hintBitPack : Callee (fun S => hintBitPackContract X86_64.abi S) D P.hintBitPack
  rej8 : Callee (fun S => rejNTT8Contract X86_64.abi S) D P.rej8
  expandMask4 : Callee (fun S => expandMask4Contract X86_64.abi S) D P.expandMask4
  expandMask8 : Callee (fun S => expandMask8Contract X86_64.abi S) D P.expandMask8
  ahead : ∀ ℓ c, P.ahead ℓ = some c → Callee (fun _ => Sample.Lanes.aheadKOf ℓ) D c
  dot : ∀ c, c = 4 ∨ c = 5 ∨ c = 7 → Callee (fun S => dotContract c P.montgomery X86_64.abi S) D (P.dot c)
  addWin : Callee (fun S => addWindowsContract X86_64.abi S) D P.addWin
  windows : Callee (fun S => windowsContract X86_64.abi S) D P.windows
  smallTable : ∀ η, η = 2 ∨ η = 4 → Callee (fun S => smallTableContract η X86_64.abi S) D (P.smallTable η)
  /-- `vg_mldsa_rej_ntt_poly8`'s result depends only on its public data (its seeds). -/
  rej8Ret : RetPub (rejNTT8Contract X86_64.abi rej8.S) P.rej8
  /-- `vg_mldsa_rej_ntt_poly8` succeeds only if `RejNTTPoly` finishes within `maxBounds` on each seed. -/
  rej8Max : ∀ s t s', (rejNTT8Contract X86_64.abi rej8.S).pre s → Exec isa P.rej8 s t s' →
    (s'.gpr .rax).setWidth 32 = 1 → ∀ k < 8, (rejNTTPoly maxBounds.rejNTT (seed4 s.mem (s.gpr .rdi) k)).isSome
  /-- `vg_mldsa_sample_in_ball`'s result depends only on its public data (`c̃`). -/
  ballRet : RetPub (sampleInBallContract X86_64.abi ball.S) P.ball
  /-- `vg_mldsa_sample_in_ball` succeeds only if `SampleInBall` finishes within `maxBounds`. -/
  ballMax : ∀ s t s', (sampleInBallContract X86_64.abi ball.S).pre s → Exec isa P.ball s t s' →
    (s'.gpr .rax).setWidth 32 = 1 →
    (sampleInBall ((s.gpr .rdx).setWidth 32).toNat maxBounds.ball (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat)).isSome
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

end

/-! ## `NTT` and `NTT⁻¹` in place -/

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

theorem ipPre {t : Poly → Poly} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {f : Ptr}
    (hc : ipChk (rbs ++ wbs) wbs f = true) (hA : ArgsIn [.ptr f, .ptr (sc oPS)] s s1)
    (hr : Reduced s.mem (pa s f)) :
    (inPlaceContract X86_64.abi t S).pre (s1.callEntry.withRegions [] [pR (pa s f), pR (pa s (sc oPS))]) := by
  obtain ⟨_, _, i1, i2, d12, _, _⟩ := ipChk_spec hc
  obtain ⟨h1, h2⟩ := argsIn2 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [] [pR (pa s f), pR (pa s (sc oPS))]
  sig_pre [inPlaceContract, inPlaceSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [h1, h2, Arg.val]
  refine ⟨hwf, trivial, A.L.disj d12, A.ret i1 hD, ?_, A.L.nwp i1, A.L.nwp i2, ?_⟩
  · refine Sig.conj_cons.mpr ⟨A.ret i2 hD, ?_⟩
    exact conj_stk [pR (pa s f), pR (pa s (sc oPS))] (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.stk hS i1, A.stk hS i2⟩)
  · exact (A.red i1 hD).mpr hr

theorem ipAt_ok {t : Poly → Poly} {v : Bool} {i : Nat} {n : String} {c : Prog isa}
    (C : Callee (fun S => inPlaceContract X86_64.abi t S) D c) (hsl : v = true → SL[i]? = some n)
    {s : State} (L : Lay D SL rbs wbs s) {f : Ptr} (hc : ipChk (rbs ++ wbs) wbs f = true)
    (hr : Reduced s.mem (pa s f)) :
    WP isa (callV v i n c [.ptr f, .ptr (sc oPS)]) s fun s' => PPostB D s s' [(f, 1024), (sc oPS, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ PolyIs s'.mem (pa s f) (t (polyAt s.mem (pa s f))) := by
  obtain ⟨w1, w2, i1, _, _, b1, o1⟩ := ipChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm (by simp [Arg.ok, b1, o1]; decide) L hsl
    (fun s1 hA hm k => ipPre C.hS (At.of L hm k) hc hA hr) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))
    (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨h1, _⟩ := argsIn2 hA
  sig_post [inPlaceContract, inPlaceSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [h1, Arg.val, hm₂, ← State.callEntry_mem, A.poly i1 hD] at hq
  exact hq

theorem ipAt_tr {t : Poly → Poly} {v : Bool} {i : Nat} {n : String} {c : Prog isa}
    (C : Callee (fun S => inPlaceContract X86_64.abi t S) D c) (hsl : v = true → SL[i]? = some n)
    {f : Ptr} (hc : ipChk (rbs ++ wbs) wbs f = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ Reduced x.mem (pa x f) ∧ Reduced y.mem (pa y f))
      (callV v i n c [.ptr f, .ptr (sc oPS)]) fun _ _ => True := by
  obtain ⟨w1, w2, i1, i2, _, b1, o1⟩ := ipChk_spec hc
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) (by simp [Arg.ok, b1, o1]; decide) (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, rx, ry⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, ipPre (t := t) C.hS (At.of R.lx hmx kx) hc hAx rx, ipPre (t := t) C.hS (At.of R.ly hmy ky) hc hAy ry, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2)),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
        by rw [ky.2.1, ky.2.2]; exact Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2)),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  sig_pub [Contract.mxFree, inPlaceContract, inPlaceSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hy1, hy2, Arg.val, R.pa i1, R.pa i2,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## Products -/

/-- What a call of `vg_mldsa_multiply_ntt` on `h`, `f`, `g` needs of the layout. -/
def mulChk (bs wbs : List (Reg × Nat)) (h f g : Ptr) : Bool :=
  inB wbs h 1024 && inB bs h 1024 && inB bs f 1024 && inB bs g 1024 && sepB bs h 1024 f 1024 &&
    sepB bs h 1024 g 1024 && decide (h.1 ∈ bases) && decide (h.2 < 2 ^ 31) && decide (f.1 ∈ bases) &&
    decide (f.2 < 2 ^ 31) && decide (g.1 ∈ bases) && decide (g.2 < 2 ^ 31)

theorem mulChk_spec {bs wbs : List (Reg × Nat)} {h f g : Ptr} (hc : mulChk bs wbs h f g = true) :
    inB wbs h 1024 = true ∧ inB bs h 1024 = true ∧ inB bs f 1024 = true ∧ inB bs g 1024 = true ∧
      sepB bs h 1024 f 1024 = true ∧ sepB bs h 1024 g 1024 = true ∧
      ([Arg.ptr h, .ptr f, .ptr g].all Arg.ok) = true := by
  simp only [mulChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, by simp [Arg.ok, h7, h8, h9, h10, h11, h12]⟩

theorem mulPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {h f g : Ptr}
    (hc : mulChk (rbs ++ wbs) wbs h f g = true) (hA : ArgsIn [.ptr h, .ptr f, .ptr g] s s1)
    (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    (productContract P.montgomery X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s f), pR (pa s g)] [pR (pa s h)]) := by
  obtain ⟨_, i1, i2, i3, d12, d13, _⟩ := mulChk_spec hc
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s f), pR (pa s g)] [pR (pa s h)]
  sig_pre [productContract, mulSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, Arg.val]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.ret i1 hD, A.ret i2 hD, ?_, A.L.nwp i1, A.L.nwp i2,
    A.L.nwp i3, A.red' i2 hD rf, A.red' i3 hD rg⟩
  refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [pR (pa s h), pR (pa s f), pR (pa s g)] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩

theorem mulAt_ok {P : Prims} (C : Callee (fun S => productContract P.montgomery X86_64.abi S) D P.mul)
    (hS : SlotsOk P SL)
    {s : State} (L : Lay D SL rbs wbs s) {h f g : Ptr} (hc : mulChk (rbs ++ wbs) wbs h f g = true)
    (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    WP isa (mulAt P h f g) s fun s' => PPostB D s s' [(h, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s h) (product P.montgomery (polyAt s.mem (pa s f)) (polyAt s.mem (pa s g))) := by
  obtain ⟨w1, i1, i2, i3, _, _, ok⟩ := mulChk_spec hc
  have hsl := hS.mul
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hsl
    (fun s1 hA hm k => mulPre C.hS (At.of L hm k) hc hA rf rg)
    (Covers.append_left (Covers.cons (L.cR i2) (L.cR i3)) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  sig_post [productContract, mulSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, Arg.val, hm₂, A.poly' i2 hD, A.poly' i3 hD] at hq
  exact hq

theorem mulAt_tr {P : Prims} (C : Callee (fun S => productContract P.montgomery X86_64.abi S) D P.mul)
    (hS : SlotsOk P SL)
    {h f g : Ptr} (hc : mulChk (rbs ++ wbs) wbs h f g = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ (Reduced x.mem (pa x f) ∧ Reduced x.mem (pa x g)) ∧
      (Reduced y.mem (pa y f) ∧ Reduced y.mem (pa y g))) (mulAt P h f g) fun _ _ => True := by
  obtain ⟨w1, i1, i2, i3, _, _, ok⟩ := mulChk_spec hc
  have hsl := hS.mul
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) ok (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, ⟨rfx, rgx⟩, ⟨rfy, rgy⟩⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, mulPre (P := P) C.hS (At.of R.lx hmx kx) hc hAx rfx rgx, mulPre (P := P) C.hS (At.of R.ly hmy ky) hc hAy rfy rgy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (Covers.cons (R.lx.cR i2) (R.lx.cR i3)) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (Covers.cons (R.ly.cR i2) (R.ly.cR i3)) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3⟩ := argsIn3 hAx
  obtain ⟨hy1, hy2, hy3⟩ := argsIn3 hAy
  sig_pub [Contract.mxFree, productContract, mulSig, X86_64.abi, VG.X86_64.argRegs]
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
    (rf : ∀ j < c, Reduced s.mem (pa s (famP f j))) (rg : ∀ j < c, Reduced s.mem (pa s (famP g j))) :
    (dotContract c P.montgomery X86_64.abi S).pre (s1.callEntry.withRegions [⟨pa s f, c * 256 * 4⟩, ⟨pa s g, c * 256 * 4⟩]
      [pR (pa s h)]) := by
  obtain ⟨_, i1, i3, i4, d1, d2, hfam, _⟩ := dotChk_spec hc
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp)
    [⟨pa s f, c * 256 * 4⟩, ⟨pa s g, c * 256 * 4⟩] [pR (pa s h)]
  sig_pre [dotContract, dotSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, Arg.val]
  have pos : ∀ {p : Ptr}, (∀ j < c, inB (rbs ++ wbs) (famP p j) 1024 = true) → (∀ j < c, Reduced s.mem (pa s (famP p j))) →
      ∀ j < c, PositiveReduced (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s p + BitVec.ofNat 64 (1024 * j)) :=
    fun hi hr j hj k hk => by
      rw [← pa_famP, A.coeff' (hi j hj) hD (by exact hk)]
      exact Nat.lt_trans (hr j hj k hk) (by decide)
  refine ⟨hwf, trivial, trivial, A.L.disj d1, A.L.disj d2, A.ret i1 hD, A.ret i3 hD, ?_, A.L.nwp i1, A.L.nwp i3, A.L.nwp i4,
    pos (fun j hj => (hfam j hj).1) rf, pos (fun j hj => (hfam j hj).2) rg⟩
  refine Sig.conj_cons.mpr ⟨A.ret i4 hD, conj_stk [pR (pa s h), ⟨pa s f, c * 256 * 4⟩, ⟨pa s g, c * 256 * 4⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i3, A.stk hS i4⟩


theorem dotAt_ok {P : Prims} {c : Nat} (C : Callee (fun S => dotContract c P.montgomery X86_64.abi S) D (P.dot c))
    (hsl : P.viaSlots = true → SL[2]? = some (dotName c ++ P.nsfx))
    {s : State} (L : Lay D SL rbs wbs s) {h f g : Ptr} (hc : dotChk (rbs ++ wbs) wbs h f g c = true)
    (rf : ∀ j < c, Reduced s.mem (pa s (famP f j))) (rg : ∀ j < c, Reduced s.mem (pa s (famP g j))) :
    WP isa (dotAt P c h f g) s fun s' => PPostB D s s' [(h, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s h) (encode P.montgomery (dotNTT (fun j => polyAt s.mem (pa s (famP f j)))
        (fun j => polyAt s.mem (pa s (famP g j))) c)) := by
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
  rw [VG.Proof.MlDsa.Arith.dotNTT_congr (fun j hj => by rw [← pa_famP, A.poly' (hfam j hj).1 hD])
    (fun j hj => by rw [← pa_famP, A.poly' (hfam j hj).2 hD])] at hq
  exact hq

theorem dotAt_tr {P : Prims} {c : Nat} (C : Callee (fun S => dotContract c P.montgomery X86_64.abi S) D (P.dot c))
    (hsl : P.viaSlots = true → SL[2]? = some (dotName c ++ P.nsfx))
    {h f g : Ptr} (hc : dotChk (rbs ++ wbs) wbs h f g c = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧
      ((∀ j < c, Reduced x.mem (pa x (famP f j))) ∧ ∀ j < c, Reduced x.mem (pa x (famP g j))) ∧
      ((∀ j < c, Reduced y.mem (pa y (famP f j))) ∧ ∀ j < c, Reduced y.mem (pa y (famP g j))))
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
  decide (p.η = 2 ∨ p.η = 4) && decide (0 < p.τ ∧ p.τ ≤ 60 ∧ 0 < 255 / (2 * tabB p.η) ∧ tabB p.η * p.τ ≤ 4096 ∧
    255 / (2 * tabB p.η) * (2 * tabB p.η) ≤ 255 ∧ p.τ * (2 * tabB p.η) ≤ 4096)

/-- What `csAt` on `f` and the table at `t` needs of the layout. -/
def csChk (p : Params) (bs wbs : List (Reg × Nat)) (neg : Bool) (f t : Ptr) : Bool :=
  inB wbs f 1024 && inB bs f 1024 && inB bs (sc oWN) 244 && inB bs (tabP neg t) 768 && inB bs t 1024 &&
    sepB bs f 1024 (sc oWN) 244 && sepB bs f 1024 (tabP neg t) 768 &&
    [Arg.ptr f, .ptr (sc oWN), .ptr (tabP neg t)].all Arg.ok && csParams p

/-- What `csAt` needs of the state: a polynomial at `f`, the windows of the
challenge `c`, and a table at `t`. -/
structure CsIn (p : Params) (c : IPoly) (f t : Ptr) (l : List Byte) (s : State) : Prop where
  red : Reduced s.mem (pa s f)
  win : WinAt s.mem (pa s (sc oWN)) c
  tab : TableOf 1024 s.mem (pa s t) (tabB p.η) fun i => (bitUnpack l p.η p.η)[i]!

theorem csChk_spec {p : Params} {bs wbs : List (Reg × Nat)} {neg : Bool} {f t : Ptr} (hc : csChk p bs wbs neg f t = true) :
    inB wbs f 1024 = true ∧ inB bs f 1024 = true ∧ inB bs (sc oWN) 244 = true ∧ inB bs (tabP neg t) 768 = true ∧
      inB bs t 1024 = true ∧ sepB bs f 1024 (sc oWN) 244 = true ∧ sepB bs f 1024 (tabP neg t) 768 = true ∧
      [Arg.ptr f, .ptr (sc oWN), .ptr (tabP neg t), .imm p.τ, .imm (255 / (2 * tabBias p)), .imm (tabBias p * p.τ)].all Arg.ok = true ∧
      (p.η = 2 ∨ p.η = 4) ∧ (0 < p.τ ∧ p.τ ≤ 60 ∧ 0 < 255 / (2 * tabB p.η) ∧ tabB p.η * p.τ ≤ 4096 ∧
        255 / (2 * tabB p.η) * (2 * tabB p.η) ≤ 255 ∧ p.τ * (2 * tabB p.η) ≤ 4096) := by
  simp only [csChk, csParams, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
  have e : tabBias p = tabB p.η := rfl
  have hd := Nat.div_le_self 255 (2 * tabB p.η)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h8 ⊢
  rw [e]
  exact ⟨h8.1, h8.2.1, h8.2.2, decide_eq_true (by omega_using [h9]), decide_eq_true (by omega_using [hd]),
    decide_eq_true (by omega_using [h9])⟩

/-- The state a call of `vg_mldsa_add_windows` finds. -/
theorem csIn_call {p : Params} {s s1 : State} {neg : Bool} {f t : Ptr} {c : IPoly} {l : List Byte}
    (hc : csChk p (rbs ++ wbs) wbs neg f t = true) (hD : 8 ≤ D) (hC : Chal p.τ c) (A : At D SL rbs wbs s s1)
    (h : CsIn p c f t l s) :
    Reduced (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s f) ∧
      WinAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s (sc oWN)) c ∧
      TableOf 1024 (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s t) (tabB p.η)
        fun i => (bitUnpack l p.η p.η)[i]! := by
  obtain ⟨_, i1, i2, _, i4, _, _, _, hp⟩ := csChk_spec hc
  exact ⟨A.red' i1 hD h.red, h.win.congr hC (by omega_using [hp]) (bytes_of_bytesAt (A.bytes' i2 hD)),
    h.tab.congr (bytes_of_bytesAt (A.bytes' i4 hD))⟩

theorem pa_tabP (s : State) (neg : Bool) (t : Ptr) : pa s (tabP neg t) = bif neg then pa s t + 256 else pa s t := by
  simp only [pa]
  cases neg with
  | false => rfl
  | true => rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl

theorem csWin {p : Params} {s s1 : State} {neg : Bool} {f t : Ptr} {c : IPoly} {l : List Byte}
    (hc : csChk p (rbs ++ wbs) wbs neg f t = true) (hD : 8 ≤ D) (hC : Chal p.τ c) (A : At D SL rbs wbs s s1)
    (h : CsIn p c f t l s) :
    WindowsPre (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s f) (pa s (sc oWN)) (pa s (tabP neg t))
      (BitVec.ofNat 64 p.τ).toNat (BitVec.ofNat 64 (255 / (2 * tabBias p))).toNat (BitVec.ofNat 64 (tabBias p * p.τ)).toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, hη, hp⟩ := csChk_spec hc
  obtain ⟨r, w, t'⟩ := csIn_call hc hD hC A h
  have hW := windowsPre hη r hC w t' (group := 255 / (2 * tabB p.η)) (by omega_using [hp])
  have e : tabBias p = tabB p.η := rfl
  have := Nat.div_le_self 255 (2 * tabB p.η)
  rw [e, toNat64 (by omega_using [hp]), toNat64 (by omega_using [this]), toNat64 (by omega_using [hp]), pa_tabP]
  cases neg with
  | false => exact hW.1
  | true => exact hW.2

theorem csPre {p : Params} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {neg : Bool} {f t : Ptr}
    {c : IPoly} {l : List Byte} (hc : csChk p (rbs ++ wbs) wbs neg f t = true)
    (hA : ArgsIn [.ptr f, .ptr (sc oWN), .ptr (tabP neg t), .imm p.τ, .imm (255 / (2 * tabBias p)), .imm (tabBias p * p.τ)] s s1)
    (hC : Chal p.τ c) (h : CsIn p c f t l s) :
    (addWindowsContract X86_64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s (sc oWN), 244⟩, ⟨pa s (tabP neg t), 768⟩] [pR (pa s f)]) := by
  obtain ⟨_, i1, i2, i3, _, d12, d13, _, _⟩ := csChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64, 64, 64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp)
    [⟨pa s (sc oWN), 244⟩, ⟨pa s (tabP neg t), 768⟩] [pR (pa s f)]
  have hW := csWin hc hD hC A h
  sig_pre [addWindowsContract, addWindowsSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, e5, e6, Arg.val]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.ret i1 hD, A.ret i2 hD, ?_, A.L.nwp i1, A.L.nwp i2,
    A.L.nwp i3, hW⟩
  refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [pR (pa s f), ⟨pa s (sc oWN), 244⟩, ⟨pa s (tabP neg t), 768⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩

theorem csAt_ok {P : Prims} {p : Params} (C : Callee (fun S => addWindowsContract X86_64.abi S) D P.addWin)
    (hS : SlotsOk P SL) {s : State} (L : Lay D SL rbs wbs s) {neg : Bool} {f t : Ptr} {c : IPoly} {l : List Byte} {F : Poly}
    (hc : csChk p (rbs ++ wbs) wbs neg f t = true) (hC : Chal p.τ c) (h : CsIn p c f t l s) (hF : PolyIs s.mem (pa s f) F) :
    WP isa (csAt P p neg f t) s fun s' => PPostB D s s' [(f, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s f) ((bif neg then sub else add) F
        (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq (bitUnpack l p.η p.η)))))) := by
  obtain ⟨w1, i1, i2, i3, _, _, _, ok, hp⟩ := csChk_spec hc
  have hsl := hS.addWin
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hsl
    (fun s1 hA hm k => csPre C.hS (At.of L hm k) hc hA hC h)
    (Covers.append_left (Covers.cons (L.cR i2) (L.cR i3)) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hA
  have h' := csIn_call hc hD hC A h
  sig_post [addWindowsContract, addWindowsSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, e4, e6, Arg.val, hm₂] at hq
  have e : tabBias p = tabB p.η := rfl
  have hF' : PolyIs (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s f) F := ⟨h'.1, (A.poly' i1 hD).trans hF.2⟩
  rw [e, toNat64 (by omega_using [hp]), toNat64 (by omega_using [hp]), pa_tabP] at hq
  have hb : tabB p.η * p.τ ≤ q := Nat.le_trans hp.2.2.2.2.1 (by decide)
  cases neg with
  | false => exact add_windows hC h'.2.1 h'.2.2 hb hF' hq
  | true => exact sub_windows hC h'.2.1 h'.2.2 hb hF' hq

theorem csAt_tr {P : Prims} {p : Params} (C : Callee (fun S => addWindowsContract X86_64.abi S) D P.addWin)
    (hS : SlotsOk P SL) {neg : Bool} {f t : Ptr} (hc : csChk p (rbs ++ wbs) wbs neg f t = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ ∃ c, Chal p.τ c ∧ (∃ l, CsIn p c f t l x) ∧ ∃ l, CsIn p c f t l y)
      (csAt P p neg f t) fun _ _ => True := by
  obtain ⟨w1, i1, i2, i3, _, _, _, ok, hp⟩ := csChk_spec hc
  have hsl := hS.addWin
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) ok (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, c, hC, ⟨_, hx⟩, ⟨_, hy⟩⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, csPre C.hS (At.of R.lx hmx kx) hc hAx hC hx, csPre C.hS (At.of R.ly hmy ky) hc hAy hC hy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (Covers.cons (R.lx.cR i2) (R.lx.cR i3)) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (Covers.cons (R.ly.cR i2) (R.ly.cR i3)) (Covers.right (R.ly.cW w1)),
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
  sig_pub [Contract.mxFree, addWindowsContract, addWindowsSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hx5, hx6, hy1, hy2, hy3, hy4, hy5, hy6, Arg.val, toNat64 (show p.τ < 2 ^ 32 by omega_using [hp]), hl]
  simp only [R.pa i1, R.pa i2, R.pa i3, Ax.rsp, Ay.rsp, R.rsp, and_self]

/-! ## The challenge's windows -/

/-- What a call of `vg_mldsa_windows` on `c` needs of the layout. -/
def winChk (bs wbs : List (Reg × Nat)) (c : Ptr) : Bool :=
  inB wbs (sc oWN) 244 && inB bs (sc oWN) 244 && inB bs c 1024 && sepB bs c 1024 (sc oWN) 244 &&
    [Arg.ptr c, .ptr (sc oWN)].all Arg.ok

theorem winPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {a : Ptr} {τ : Nat} {c : IPoly}
    (hc : winChk (rbs ++ wbs) wbs a = true) (hA : ArgsIn [.ptr a, .ptr (sc oWN)] s s1)
    (hC : Chal τ c) (hτ : τ ≤ 60) (h : PolyIs s.mem (pa s a) (toRq c)) :
    (windowsContract X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s a)] [⟨pa s (sc oWN), 244⟩]) := by
  simp only [winChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, d12⟩, ok⟩ := hc
  obtain ⟨e1, e2⟩ := argsIn2 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s a)] [⟨pa s (sc oWN), 244⟩]
  have hW : ChalAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s a) :=
    hC.at hτ ⟨A.red' i2 hD h.1, (A.poly' i2 hD).trans h.2⟩
  sig_pre [windowsContract, windowsSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, Arg.val]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i2 hD, ?_, A.L.nwp i2, A.L.nwp i1, hW⟩
  refine Sig.conj_cons.mpr ⟨A.ret i1 hD, conj_stk [pR (pa s a), ⟨pa s (sc oWN), 244⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i2, A.stk hS i1⟩

theorem winAt_ok {P : Prims} (C : Callee (fun S => windowsContract X86_64.abi S) D P.windows)
    {s : State} (L : Lay D SL rbs wbs s) {a : Ptr} {τ : Nat} {c : IPoly} (hc : winChk (rbs ++ wbs) wbs a = true)
    (hC : Chal τ c) (hτ : τ ≤ 60) (h : PolyIs s.mem (pa s a) (toRq c)) :
    WP isa (windowsAt P a) s fun s' => PPostB D s s' [(sc oWN, 244)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ WinAt s'.mem (pa s (sc oWN)) c := by
  have hc' := hc
  simp only [winChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, _⟩, ok⟩ := hc'
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callP_ok C.ver.1 C.nosp C.depth L.dsm ok
    (fun s1 hA hm k => winPre C.hS (At.of L hm k) hc hA hC hτ h)
    (Covers.append_left (L.cR i2) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2⟩ := argsIn2 hA
  sig_post [windowsContract, windowsSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, Arg.val, hm₂] at hq
  exact winAt_of ⟨A.red' i2 hD h.1, (A.poly' i2 hD).trans h.2⟩ hq

theorem winAt_tr {P : Prims} (C : Callee (fun S => windowsContract X86_64.abi S) D P.windows)
    {a : Ptr} {τ : Nat} (hτ : τ ≤ 60) (hc : winChk (rbs ++ wbs) wbs a = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ ∃ c, Chal τ c ∧ PolyIs x.mem (pa x a) (toRq c) ∧ PolyIs y.mem (pa y a) (toRq c))
      (windowsAt P a) fun _ _ => True := by
  have hc' := hc
  simp only [winChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, _⟩, ok⟩ := hc'
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine callP_tr C.okMx (C.ctMx fun _ _ h => h) ok
    fun x y x1 y1 ⟨R, c, hC, hx, hy⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, winPre C.hS (At.of R.lx hmx kx) hc hAx hC hτ hx, winPre C.hS (At.of R.ly hmy ky) hc hAy hC hτ hy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i2) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i2) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  have Ax := At.of R.lx hmx kx
  have Ay := At.of R.ly hmy ky
  have hl : bytesAt (x1.mem.writeW (x1.gpr .rsp - 8) (x1.unknowns 0)) (pa x a) 1024 =
      bytesAt (y1.mem.writeW (y1.gpr .rsp - 8) (y1.unknowns 0)) (pa y a) 1024 := by
    rw [Ax.bytes' i2 hD, Ay.bytes' i2 hD, R.pa i2]
    exact polyIs_bytes (R.pa i2 ▸ hx) hy
  sig_pub [Contract.mxFree, windowsContract, windowsSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hy1, hy2, Arg.val, hl]
  simp only [R.pa i1, R.pa i2, Ax.rsp, Ay.rsp, R.rsp, and_self]

/-! ## The tables of small polynomials -/

/-- What a call of `vg_mldsa_small_table{η}` on `v` to `t` needs of the layout. -/
def tabChk (η : Nat) (bs wbs : List (Reg × Nat)) (v t : Ptr) : Bool :=
  inB wbs t 1024 && inB bs t 1024 && inB bs v (32 * bitlen (η + η)) && sepB bs v (32 * bitlen (η + η)) t 1024 &&
    [Arg.ptr v, .ptr t].all Arg.ok

theorem tabPre {S η : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {v t : Ptr}
    (hc : tabChk η (rbs ++ wbs) wbs v t = true) (hA : ArgsIn [.ptr v, .ptr t] s s1) :
    (smallTableContract η X86_64.abi S).pre (s1.callEntry.withRegions [⟨pa s v, 32 * bitlen (η + η)⟩] [pR (pa s t)]) := by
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

theorem tabAt_ok {P : Prims} {η : Nat} (C : Callee (fun S => smallTableContract η X86_64.abi S) D (P.smallTable η))
    {s : State} (L : Lay D SL rbs wbs s) {v t : Ptr} (hc : tabChk η (rbs ++ wbs) wbs v t = true) :
    WP isa (smallTableAt P η v t) s fun s' => PPostB D s s' [(t, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      TableOf 1024 s'.mem (pa s t) (tabB η) fun i => (bitUnpack (bytesAt s.mem (pa s v) (32 * bitlen (η + η))) η η)[i]! := by
  have hc' := hc
  simp only [tabChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, _⟩, ok⟩ := hc'
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callP_ok C.ver.1 C.nosp C.depth L.dsm ok
    (fun s1 hA hm k => tabPre C.hS (At.of L hm k) hc hA)
    (Covers.append_left (L.cR i2) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2⟩ := argsIn2 hA
  sig_post [smallTableContract, smallTableSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, Arg.val, hm₂, A.bytes' i2 hD] at hq
  exact hq

theorem tabAt_tr {P : Prims} {η : Nat} (C : Callee (fun S => smallTableContract η X86_64.abi S) D (P.smallTable η))
    {v t : Ptr} (hc : tabChk η (rbs ++ wbs) wbs v t = true) :
    RelCT isa (LRel D SL rbs wbs) (smallTableAt P η v t) fun _ _ => True := by
  have hc' := hc
  simp only [tabChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, _⟩, ok⟩ := hc'
  refine callP_tr C.okMx (C.ctMx fun _ _ h => h) ok
    fun x y x1 y1 R ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, tabPre C.hS (At.of R.lx hmx kx) hc hAx, tabPre C.hS (At.of R.ly hmy ky) hc hAy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i2) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i2) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  sig_pub [Contract.mxFree, smallTableContract, smallTableSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hy1, hy2, Arg.val, R.pa i1, R.pa i2,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

end

end VG.Proof.MlDsa.X86_64.Sign
