module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Pair
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Result
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase

/-!
# A pair of the matrix, whatever its third state computes

`Kem16P.pairOf`, whose three main squeezes are any programs `sq 0`, `sq 1`
and `sq 2` that squeeze a block of both streams (`SqPost`), may use the third
state and more regions `X`, and keep a fact `J k` about the memory:
`pairOf_ok`, what the pair does, and `pairOf_relCT`, that it leaks only public
pointers and the public seed if its main squeezes do.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR)
open VG.Proof.Sha3.AArch64.Neon.X2 (callR)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Paired (Context stepWrites ProgressW accepted seedState seedBytes
  pairRegs pairWorkingRegs finishCode finish_ok rateR21 Rate21 Blocks blockAt streamR block_sub BeginInput
  finish_relCT parse_relCT exec_post seq_parts)
open VG.Proof.MlKem.AArch64.Hybrid (beginRegs3 pairWrites3 frame startWrites stepRegs step3Writes startRegs3
  blockAt_eq Prepared3)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq)
open VG.Proof.Sha3 (iterF iterF_succ)
open VG.Spec.Sha3 (stateAt bytesAt keccakF)
open VG.Spec.MlKem
open VG.Proof.MlKem

/-- What the pair's memory is, its main squeezes also writing `X`. -/
structure LayX (p st : Addr) (X : List Region) (s : State) : Prop where
  scratch : Covers [⟨p, 2048⟩] s.wr
  state : Covers [stR st] s.wr
  sp : 128 ≤ s.sp.toNat
  dSP : (stR st).Disjoint ⟨p, 2048⟩
  fP : (frame s.sp).Disjoint ⟨p, 2048⟩
  fS : (frame s.sp).Disjoint (stR st)
  dPX : ∀ r ∈ X, (Region.mk p 2048).Disjoint r

/-- After the initialization and `k` of the three main squeezes, from the pair's entry `s₀`. -/
structure SInvX (s₀ : State) (p st : Addr) (X : List Region) (A B : Spec.Sha3.State) (J : Nat → Mem → Prop) (k : Nat)
    (s : State) : Prop where
  keep : Keep startRegs3 s₀ s
  pair : PairAt s.mem p (iterF k A) (iterF k B)
  ptr : s.gpr .x19 = p
  pa : s.gpr .x20 = blockAt (p + 400) k
  pb : s.gpr .x21 = blockAt (p + 904) k
  frame : Frame (startWrites p st s₀.sp ++ X) s₀.mem s.mem
  saved : Noise.Saved p s₀ s.mem
  oa : Blocks s.mem (p + 400) k A
  ob : Blocks s.mem (p + 904) k B
  extra : J k s.mem

/-- What main squeeze `k` does. -/
structure SqPost (p st : Addr) (X : List Region) (A B : Spec.Sha3.State) (J : Nat → Mem → Prop) (k : Nat)
    (s t : State) : Prop where
  keep : Keep stepRegs s t
  frame : Frame (step3Writes p (blockAt (p + 400) k) (blockAt (p + 904) k) st s.sp ++ X) s.mem t.mem
  pair : PairAt t.mem p (keccakF (iterF k A)) (keccakF (iterF k B))
  ra : Rate21 t.mem (blockAt (p + 400) k) (keccakF (iterF k A))
  rb : Rate21 t.mem (blockAt (p + 904) k) (keccakF (iterF k B))
  pa : t.gpr .x20 = blockAt (p + 400) k + 168
  pb : t.gpr .x21 = blockAt (p + 904) k + 168
  extra : J (k + 1) t.mem

theorem SInvX.next {s₀ s t : State} {p st : Addr} {X : List Region} {A B : Spec.Sha3.State} {J : Nat → Mem → Prop}
    {k : Nat} (hk : k < 3) (hl : LayX p st X s₀) (h : SInvX s₀ p st X A B J k s) (q : SqPost p st X A B J k s t) :
    SInvX s₀ p st X A B J (k + 1) t := by
  have sub : ∀ {o n : Nat}, o + n ≤ 2048 → Region.Sub ⟨p + BitVec.ofNat 64 o, n⟩ ⟨p, 2048⟩ :=
    fun h => Offset.sub_base p h
  have ft := q.frame
  rw [h.keep.sp] at ft
  have dP : ∀ {o : Nat}, o + 504 ≤ 2048 → (Hybrid.frame s₀.sp).Disjoint (streamR (p + BitVec.ofNat 64 o)) :=
    fun h => hl.fP.sub_right (sub h)
  have dX : ∀ {o n : Nat}, o + n ≤ 2048 → ∀ r ∈ X, (Region.mk (p + BitVec.ofNat 64 o) n).Disjoint r :=
    fun ho r hr => (hl.dPX r hr).sub_left (sub ho)
  refine ⟨(h.keep.trans q.keep).mono (by decide), by simpa only [iterF_succ] using q.pair,
    (q.keep.get .x19).trans h.ptr, ?_, ?_, h.frame.trans (ft.sub fun r hr => ?_), h.saved.frame ft fun r hr => ?_,
    ?_, ?_, q.extra⟩
  · rw [q.pa]
    show (p + 400 + BitVec.ofNat 64 (168 * k)) + BitVec.ofNat 64 168 = p + 400 + BitVec.ofNat 64 (168 * (k + 1))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 168 * k + 168 = 168 * (k + 1) by omega_arith]
  · rw [q.pb]
    show (p + 904 + BitVec.ofNat 64 (168 * k)) + BitVec.ofNat 64 168 = p + 904 + BitVec.ofNat 64 (168 * (k + 1))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 168 * k + 168 = 168 * (k + 1) by omega_arith]
  · simp only [step3Writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    have big : ∀ {r : Region}, Region.Sub r ⟨p, 2048⟩ → ∃ r' ∈ startWrites p st s₀.sp ++ X, Region.Sub r r' :=
      fun h => ⟨⟨p, 2048⟩, by simp [startWrites], h⟩
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | hX
    · exact big (Region.sub_prefix (by decide : 400 ≤ 2048))
    · exact big fun x hx => sub (o := 400) (n := 504) (by decide) x (block_sub _ hk x hx)
    · exact big fun x hx => sub (o := 904) (n := 504) (by decide) x (block_sub _ hk x hx)
    · exact big (sub (o := 1536) (n := 136) (by decide))
    · exact ⟨stR st, by simp [startWrites], fun _ h => h⟩
    · exact ⟨Hybrid.frame s₀.sp, by simp [startWrites], fun _ h => h⟩
    · exact ⟨r, List.mem_append_right _ hX, fun _ h => h⟩
  · simp only [step3Writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | hX
    · exact Offset.disjoint_base p (by decide) (by decide)
    · exact (Offset.disjoint p (d := 1800) (n := 48) (e := 400) (k := 504) (by decide) (by decide) (by decide)).sub_right
        (block_sub _ hk)
    · exact (Offset.disjoint p (d := 1800) (n := 48) (e := 904) (k := 504) (by decide) (by decide) (by decide)).sub_right
        (block_sub _ hk)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact (hl.dSP.sub_right (sub (o := 1800) (n := 48) (by decide))).symm
    · exact (hl.fP.sub_right (sub (o := 1800) (n := 48) (by decide))).symm
    · exact (hl.dPX r hX).sub_left (sub (o := 1800) (n := 48) (by decide))
  · exact extend_blocksP hk h.oa (by simpa only [iterF_succ] using q.ra) ft
      (Offset.base_disjoint p (by decide) (by decide)) (Offset.disjoint p (by decide) (by decide) (by decide))
      (Offset.disjoint p (by decide) (by decide) (by decide)) (hl.dSP.sub_right (sub (by decide)))
      (dP (by decide)) (dX (by decide))
  · refine extend_blocksP hk h.ob (by simpa only [iterF_succ] using q.rb) (ft.mono ?_)
      (Offset.base_disjoint p (by decide) (by decide))
      (Offset.disjoint p (d := 400) (n := 504) (e := 904) (k := 504) (by decide) (by decide) (by decide)).symm
      (Offset.disjoint p (by decide) (by decide) (by decide)) (hl.dSP.sub_right (sub (by decide)))
      (dP (by decide)) (dX (by decide))
    intro r hr; simp only [step3Writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with (h | h | h | h | h | h) | h <;> simp [h]

/-- The initialization and the three main squeezes. -/
def startXCode (L : KemLay) (sb ss a b : Nat) (sq : Nat → Prog isa) : Prog isa :=
  .seq (Impl.MlKem.AArch64.Paired.initCall sb ss a b L.k) (.seq (sq 0) (.seq (sq 1) (sq 2)))

/-- What a pair needs of its memory, beyond `Paired.BeginInput`. -/
structure InputX (p outA outB table st : Addr) (X : List Region) (s : State) : Prop where
  lay : LayX p st X s
  h28 : s.gpr .x27 = st
  tS : (Region.mk table 4096).Disjoint (stR st)
  tF : (Region.mk table 4096).Disjoint (frame s.sp)
  tX : ∀ r ∈ X, (Region.mk table 4096).Disjoint r

/-- After the initialization, no main squeeze has run. -/
theorem initX_ok (L : KemLay) {s : State} {p seed outA outB table st : Addr} {X : List Region} {J : Nat → Mem → Prop}
    {sb ss a b oa ob : Nat} (hss : ss < 65536) (hsb : sb + 32 ≤ 32768)
    (h : BeginInput sb ss oa ob p seed outA outB table s) (hh : InputX p outA outB table st X s)
    (hJ : ∀ m, Frame [⟨p, 2048⟩] s.mem m → J 0 m) :
    WP isa (Impl.MlKem.AArch64.Paired.initCall sb ss a b L.k) s
      (SInvX s p st X (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) J 0) :=
  WP.mono (Paired.initCall_ok hss hsb h.ptr h.seedPtr h.readable hh.lay.scratch h.separate)
    fun u ⟨ku, fi, sv, h19, h20, h21, _, pair⟩ =>
      ⟨ku.mono (by decide), pair, h19, by rw [h20]; exact (BitVec.add_zero _).symm,
        by rw [h21]; exact (BitVec.add_zero _).symm, fi.mono (by simp [startWrites]), sv,
        fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _), hJ _ fi⟩

/-- Main squeezes that each do `SqPost`. -/
theorem squeezeX_ok {s₀ s : State} {p st : Addr} {X : List Region} {A B : Spec.Sha3.State} {J : Nat → Mem → Prop}
    {sq : Nat → Prog isa} (hl : LayX p st X s₀)
    (hsq : ∀ k < 3, ∀ v, SInvX s₀ p st X A B J k v → WP isa (sq k) v (SqPost p st X A B J k v))
    (h : SInvX s₀ p st X A B J 0 s) :
    WP isa (.seq (sq 0) (.seq (sq 1) (sq 2))) s (SInvX s₀ p st X A B J 3) :=
  WP.seq (WP.mono (hsq 0 (by decide) _ h) fun _ q₀ => WP.seq (WP.mono (hsq 1 (by decide) _ (h.next (by decide) hl q₀))
    fun _ q₁ => WP.mono (hsq 2 (by decide) _ ((h.next (by decide) hl q₀).next (by decide) hl q₁))
      fun _ q₂ => ((h.next (by decide) hl q₀).next (by decide) hl q₁).next (by decide) hl q₂))

theorem startX_ok (L : KemLay) {s : State} {p seed outA outB table st : Addr} {X : List Region} {J : Nat → Mem → Prop}
    {sb ss a b oa ob : Nat} {sq : Nat → Prog isa} (hss : ss < 65536) (hsb : sb + 32 ≤ 32768)
    (h : BeginInput sb ss oa ob p seed outA outB table s) (hh : InputX p outA outB table st X s)
    (hJ : ∀ m, Frame [⟨p, 2048⟩] s.mem m → J 0 m)
    (hsq : ∀ k < 3, ∀ v, SInvX s p st X (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) J k v →
      WP isa (sq k) v (SqPost p st X (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) J k v)) :
    WP isa (startXCode L sb ss a b sq) s
      (SInvX s p st X (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) J 3) :=
  WP.seq (WP.mono (initX_ok L hss hsb h hh hJ) fun _ hu => squeezeX_ok hh.lay hsq hu)

theorem Context.frameX {s t : State} {p a b c st sp : Addr} {X : List Region} (h : Context p a b c s)
    (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hs : t.sp = s.sp) (hf : Frame (startWrites p st sp ++ X) s.mem t.mem)
    (tS : (Region.mk c 4096).Disjoint (stR st)) (tF : (Region.mk c 4096).Disjoint (frame sp))
    (tX : ∀ r ∈ X, (Region.mk c 4096).Disjoint r) :
    Context p a b c t := by
  refine ⟨by simpa only [hw] using h.scratch, by simpa only [hw] using h.outA,
    by simpa only [hw] using h.outB, h.farA, h.farB, h.apart, ?_, by simpa only [hr, hw] using h.readable,
    h.tableScratch, h.tableA, h.tableB, by rw [hs]; exact h.sp48, by rw [hs]; exact h.stkP,
    by rw [hs]; exact h.stkA, by rw [hs]; exact h.stkB, by rw [hs]; exact h.stkT⟩
  exact h.artifact.frame hf (by
    intro r hh
    simp only [startWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with (rfl | rfl | rfl) | hX
    · exact h.tableScratch
    · exact tS
    · exact tF
    · exact tX _ hX)

/-- After the main squeezes, the two streams are ready to parse. -/
theorem SInvX.ready {s u : State} {p seed outA outB table st : Addr} {X : List Region} {A B : Spec.Sha3.State}
    {J : Nat → Mem → Prop} {sb ss oa ob : Nat}
    (h : BeginInput sb ss oa ob p seed outA outB table s) (hh : InputX p outA outB table st X s)
    (hu : SInvX s p st X A B J 3 u) (sy : u.syms = s.syms) : Prepared3 A B oa ob p outA outB table s u :=
  ⟨hu.keep, Context.frameX h.context hu.keep.rd hu.keep.wr hu.keep.sp hu.frame hh.tS hh.tF hh.tX, hu.ptr,
    by rw [hu.keep.get .x27 (by decide)]; exact h.outLeft, by rw [hu.keep.get .x27 (by decide)]; exact h.outRight,
    by rw [sy]; exact h.symbol, fun _ hi => hu.oa.byte hi, fun _ hi => hu.ob.byte hi⟩

/-- The writes of the pair. -/
def pairWritesX (p a b st sp : Addr) (X : List Region) : List Region := pairWrites3 p a b st sp ++ X

/-- The initialization, the main squeezes and the first parse of each stream. -/
def beginXCode (L : KemLay) (sb ss a b oa ob : Nat) (sq : Nat → Prog isa) : Prog isa :=
  .seq (Impl.MlKem.AArch64.Paired.initCall sb ss a b L.k)
    (.seq (.seq (sq 0) (.seq (sq 1) (sq 2))) (Impl.MlKem.AArch64.Paired.rejectBoth oa ob))

structure BeginXPost (A B : Spec.Sha3.State) (p a b c st : Addr) (X : List Region) (J : Mem → Prop) (s t : State) : Prop where
  keep : Keep beginRegs3 s t
  frame : Frame (pairWritesX p a b st s.sp X) s.mem t.mem
  saved : Noise.Saved p s t.mem
  progress : ProgressW A B 3 p a b c t
  flag : (t.gpr .x6).toNat = if (accepted A 3).length = 256 ∧ (accepted B 3).length = 256 then 1 else 0
  extra : J t.mem

theorem beginX_ok (L : KemLay) {s : State} {p seed outA outB table st : Addr} {X : List Region} {J : Nat → Mem → Prop}
    {sb ss a b oa ob : Nat} {sq : Nat → Prog isa} (hss : ss < 65536) (hsb : sb + 32 ≤ 32768)
    (hoa : oa < 65536) (hob : ob < 65536)
    (h : BeginInput sb ss oa ob p seed outA outB table s) (hh : InputX p outA outB table st X s)
    (hJ : ∀ m, Frame [⟨p, 2048⟩] s.mem m → J 0 m)
    (hJ3 : ∀ m m', Frame (stepWrites p outA outB s.sp) m m' → J 3 m → J 3 m')
    (hsq : ∀ k < 3, ∀ v, SInvX s p st X (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) J k v →
      WP isa (sq k) v (SqPost p st X (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) J k v)) :
    WP isa (beginXCode L sb ss a b oa ob sq) s
      (BeginXPost (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) p outA outB table st X (J 3) s) := by
  obtain combined := WP.mono_syms (startX_ok L (a := a) (b := b) hss hsb h hh hJ hsq)
    (R := fun u => WP isa (Impl.MlKem.AArch64.Paired.rejectBoth oa ob) u
      (BeginXPost (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) p outA outB table st X (J 3) s))
    (fun u hu sy => by
      refine WP.mono (Paired.parse_ok hoa hob (hu.ready h hh sy).ready hu.pair hu.saved) fun t ht' => ?_
      obtain fut : Frame (stepWrites p outA outB s.sp) u.mem t.mem := by rw [← hu.keep.sp]; exact ht'.frame
      exact ⟨(hu.keep.trans ht'.keep).mono (by simp [beginRegs3]),
        (hu.frame.mono fun r hr => by
          simp only [startWrites, pairWritesX, pairWrites3, stepWrites, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr ⊢
          rcases hr with (hr | hr | hr) | hr <;> simp only [hr, true_or, or_true]).trans
          (fut.mono fun r hr => List.mem_append_left _ (List.mem_append_left _ hr)), ht'.saved, ht'.progress, ht'.flag,
        hJ3 _ _ fut hu.extra⟩)
  exact WP.seq (WP.mono (WP.seq_iff.mp combined) fun u hu => WP.seq hu)

/-- What a pair does, in terms of the specification. -/
structure PairXPost (A B : List Byte) (p a b st : Addr) (X : List Region) (J : Mem → Prop) (s t : State) : Prop where
  keep : Keep pairRegs s t
  frame : Frame (pairWritesX p a b st s.sp X) s.mem t.mem
  reducedLeft : ReducedW (cw true) t.mem a
  reducedRight : ReducedW (cw true) t.mem b
  left : sampleNTT 280 A = none ∨ sampleNTT 280 A = some (polyAtW (cw true) t.mem a)
  right : sampleNTT 280 B = none ∨ sampleNTT 280 B = some (polyAtW (cw true) t.mem b)
  status : t.gpr .x24 = s.gpr .x24 &&& BitVec.ofNat 64
    (if (sampleNTT 280 A).isSome ∧ (sampleNTT 280 B).isSome then 1 else 0)
  extra : J t.mem

theorem pairOf_ok (L : KemLay) (hk : 0 < L.k) (hk256 : L.k ≤ 256) {s : State} {p seed outA outB table st : Addr}
    {X : List Region} {J : Nat → Mem → Prop} {sb ss off a : Nat} {sq : Nat → Prog isa}
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768) (hoa : off + 544 * a < 65536) (hob : off + 544 * (a + 1) < 65536)
    (h : BeginInput sb ss (off + 544 * a) (off + 544 * (a + 1)) p seed outA outB table s)
    (hh : InputX p outA outB table st X s)
    (hJ : ∀ m, Frame [⟨p, 2048⟩] s.mem m → J 0 m)
    (hJ3 : ∀ m m', Frame (stepWrites p outA outB s.sp) m m' → J 3 m → J 3 m')
    (hsq : ∀ k < 3, ∀ v, SInvX s p st X (seedState s.mem seed a L.k) (seedState s.mem seed (a + 1) L.k) J k v →
      WP isa (sq k) v (SqPost p st X (seedState s.mem seed a L.k) (seedState s.mem seed (a + 1) L.k) J k v))
    (h24 : s.gpr .x24 = 0 ∨ s.gpr .x24 = 1) :
    WP isa (Impl.MlKem.AArch64.Kem16P.pairOf sha3 sb ss off L a sq) s
      (PairXPost (seedBytes s.mem seed a L.k) (seedBytes s.mem seed (a + 1) L.k) p outA outB st X (J 3) s) := by
  obtain whole : WP isa (.seq (beginXCode L sb ss a (a + 1) (off + 544 * a) (off + 544 * (a + 1)) sq)
      (finishCode sha3)) s
      (PairXPost (seedBytes s.mem seed a L.k) (seedBytes s.mem seed (a + 1) L.k) p outA outB st X (J 3) s) := by
    refine WP.seq (WP.mono_syms (beginX_ok L hss hsb hoa hob h hh hJ hJ3 hsq) fun u hu sy => ?_)
    let initial : State := { s with mem := u.mem }
    obtain hk' : Keep pairWorkingRegs initial u :=
      let k := hu.keep.mono (rs' := pairWorkingRegs) (by decide)
      ⟨k.gpr, k.rd, k.wr, k.sp, k.vcs⟩
    refine WP.mono (finish_ok (sha3 := sha3) (initial := initial) hk' (Frame.refl _ _) hu.saved hu.progress
      (by rw [sy]; exact h.symbol) hu.flag (hu.keep.get .x24) h24) fun t ht => ?_
    have fut : Frame (stepWrites p outA outB s.sp) u.mem t.mem := ht.frame
    obtain ra := Paired.accepted_result hk hk256 ht.left
    obtain rb := Paired.accepted_result hk hk256 ht.right
    refine ⟨⟨ht.keep.gpr, ht.keep.rd, ht.keep.wr, ht.keep.sp, ht.keep.vcs⟩,
      hu.frame.trans (fut.mono fun r hr => List.mem_append_left _ (List.mem_append_left _ hr)),
      ht.reducedLeft, ht.reducedRight, ?_, ?_, ?_, hJ3 _ _ fut hu.extra⟩
    · rcases ra with ⟨_, ha⟩ | ⟨_, ha⟩
      · exact Or.inr ha
      · exact Or.inl ha
    · rcases rb with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact Or.inr hb
      · exact Or.inl hb
    · rw [ht.status]
      rcases ra with ⟨la, ha⟩ | ⟨la, ha⟩ <;> rcases rb with ⟨lb, hb⟩ | ⟨lb, hb⟩ <;>
        simp [ha, hb, la, lb, initial]
  simp only [Impl.MlKem.AArch64.Kem16P.pairOf, seqs]
  simp only [beginXCode, finishCode, WP.seq_iff (M := isa)] at whole ⊢
  exact whole

/-! ## Constant time -/

theorem startX_relCT (L : KemLay) {σ₁ σ₂ : State} {p seed outA outB table st : Addr} {X : List Region}
    {J₁ J₂ : Nat → Mem → Prop} {sb ss a b oa ob : Nat} {sq : Nat → Prog isa}
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768)
    (h₁ : BeginInput sb ss oa ob p seed outA outB table σ₁) (hh₁ : InputX p outA outB table st X σ₁)
    (h₂ : BeginInput sb ss oa ob p seed outA outB table σ₂) (hh₂ : InputX p outA outB table st X σ₂)
    (hJ₁ : ∀ m, Frame [⟨p, 2048⟩] σ₁.mem m → J₁ 0 m) (hJ₂ : ∀ m, Frame [⟨p, 2048⟩] σ₂.mem m → J₂ 0 m)
    (hsq₁ : ∀ k < 3, ∀ v, SInvX σ₁ p st X (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed b L.k) J₁ k v →
      WP isa (sq k) v (SqPost p st X (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed b L.k) J₁ k v))
    (hsq₂ : ∀ k < 3, ∀ v, SInvX σ₂ p st X (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed b L.k) J₂ k v →
      WP isa (sq k) v (SqPost p st X (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed b L.k) J₂ k v))
    (hct : ∀ k < 3, ∀ v₁ v₂, SInvX σ₁ p st X (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed b L.k) J₁ k v₁ →
      SInvX σ₂ p st X (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed b L.k) J₂ k v₂ →
      RelCT isa (Eq2 v₁ v₂) (sq k) TT)
    (sp : σ₁.sp = σ₂.sp) :
    RelCT isa (Eq2 σ₁ σ₂) (startXCode L sb ss a b sq) TT := by
  have b28 : σ₁.gpr .x27 = σ₂.gpr .x27 := by rw [hh₁.h28, hh₂.h28]
  have initCT : RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Paired.initCall sb ss a b L.k) TT := by
    intro t v tr ur t' v' hh et ev
    obtain ⟨rfl, rfl⟩ := hh
    exact ⟨Paired.initCall_ct sb ss a b L.k _ _ _ _ _ _ trivial trivial
      (agree_of sp (by intro r hr; rw [List.mem_singleton.mp hr]; exact b28)) et ev, trivial⟩
  refine rel_seq initCT (initX_ok L hss hsb h₁ hh₁ hJ₁) (initX_ok L hss hsb h₂ hh₂ hJ₂) fun u₁ u₂ hu₁ hu₂ => ?_
  refine rel_seq (hct 0 (by decide) _ _ hu₁ hu₂)
    (WP.mono (hsq₁ 0 (by decide) _ hu₁) fun _ q => hu₁.next (by decide) hh₁.lay q)
    (WP.mono (hsq₂ 0 (by decide) _ hu₂) fun _ q => hu₂.next (by decide) hh₂.lay q) fun v₁ v₂ hv₁ hv₂ => ?_
  exact rel_seq (hct 1 (by decide) _ _ hv₁ hv₂)
    (WP.mono (hsq₁ 1 (by decide) _ hv₁) fun _ q => hv₁.next (by decide) hh₁.lay q)
    (WP.mono (hsq₂ 1 (by decide) _ hv₂) fun _ q => hv₂.next (by decide) hh₂.lay q)
    fun w₁ w₂ hw₁ hw₂ => hct 2 (by decide) _ _ hw₁ hw₂

/-- **A pair of the matrix** leaks only public pointers and the public seed, if its main
squeezes do. -/
theorem pairOf_relCT (L : KemLay) {σ₁ σ₂ : State} {p seed outA outB table st : Addr} {X : List Region}
    {J₁ J₂ : Nat → Mem → Prop} {sb ss off a : Nat} {sq : Nat → Prog isa}
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768) (hoa : off + 544 * a < 65536) (hob : off + 544 * (a + 1) < 65536)
    (h₁ : BeginInput sb ss (off + 544 * a) (off + 544 * (a + 1)) p seed outA outB table σ₁)
    (hh₁ : InputX p outA outB table st X σ₁)
    (h₂ : BeginInput sb ss (off + 544 * a) (off + 544 * (a + 1)) p seed outA outB table σ₂)
    (hh₂ : InputX p outA outB table st X σ₂)
    (hJ₁ : ∀ m, Frame [⟨p, 2048⟩] σ₁.mem m → J₁ 0 m) (hJ₂ : ∀ m, Frame [⟨p, 2048⟩] σ₂.mem m → J₂ 0 m)
    (hJ3₁ : ∀ m m', Frame (stepWrites p outA outB σ₁.sp) m m' → J₁ 3 m → J₁ 3 m')
    (hJ3₂ : ∀ m m', Frame (stepWrites p outA outB σ₂.sp) m m' → J₂ 3 m → J₂ 3 m')
    (hsq₁ : ∀ k < 3, ∀ v, SInvX σ₁ p st X (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed (a + 1) L.k) J₁ k v →
      WP isa (sq k) v (SqPost p st X (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed (a + 1) L.k) J₁ k v))
    (hsq₂ : ∀ k < 3, ∀ v, SInvX σ₂ p st X (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed (a + 1) L.k) J₂ k v →
      WP isa (sq k) v (SqPost p st X (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed (a + 1) L.k) J₂ k v))
    (hct : ∀ k < 3, ∀ v₁ v₂,
      SInvX σ₁ p st X (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed (a + 1) L.k) J₁ k v₁ →
      SInvX σ₂ p st X (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed (a + 1) L.k) J₂ k v₂ →
      RelCT isa (Eq2 v₁ v₂) (sq k) TT)
    (sp : σ₁.sp = σ₂.sp)
    (seedA : seedState σ₁.mem seed a L.k = seedState σ₂.mem seed a L.k)
    (seedB : seedState σ₁.mem seed (a + 1) L.k = seedState σ₂.mem seed (a + 1) L.k)
    {tr ur : List Leak} {t v : State}
    (et : Exec isa (Impl.MlKem.AArch64.Kem16P.pairOf sha3 sb ss off L a sq) σ₁ tr t)
    (eu : Exec isa (Impl.MlKem.AArch64.Kem16P.pairOf sha3 sb ss off L a sq) σ₂ ur v) : tr = ur := by
  simp only [Impl.MlKem.AArch64.Kem16P.pairOf, seqs] at et eu
  obtain ⟨_, _, _, rfl, ei, et⟩ := seq_parts et
  obtain ⟨sB, _, _, rfl, es, et⟩ := seq_parts et
  obtain ⟨sC, _, _, rfl, ep, ef⟩ := seq_parts et
  obtain ⟨_, _, _, rfl, fi, eu⟩ := seq_parts eu
  obtain ⟨uB, _, _, rfl, fs, eu⟩ := seq_parts eu
  obtain ⟨uC, _, _, rfl, fp, ff⟩ := seq_parts eu
  have es' : Exec isa (startXCode L sb ss a (a + 1) sq) σ₁ _ sB := Exec.seq ei es
  have fs' : Exec isa (startXCode L sb ss a (a + 1) sq) σ₂ _ uB := Exec.seq fi fs
  have e₁ := (startX_relCT L hss hsb h₁ hh₁ h₂ hh₂ hJ₁ hJ₂ hsq₁ hsq₂ hct sp _ _ _ _ _ _
    ⟨rfl, rfl⟩ es' fs').1
  have hs := (exec_post (startX_ok L hss hsb h₁ hh₁ hJ₁ hsq₁) es').ready h₁ hh₁ (Exec.syms es')
  have hu := (exec_post (startX_ok L hss hsb h₂ hh₂ hJ₂ hsq₂) fs').ready h₂ hh₂ (Exec.syms fs')
  have e₂ := (parse_relCT hoa hob hs.ready (by rw [seedA, seedB]; exact hu.ready)
    (hs.keep.sp.trans (sp.trans hu.keep.sp.symm)) _ _ _ _ _ _ ⟨rfl, rfl⟩ ep fp).1
  have bs := exec_post (beginX_ok L hss hsb hoa hob h₁ hh₁ hJ₁ hJ3₁ hsq₁)
    (Exec.seq ei (Exec.seq es ep))
  have bu := exec_post (beginX_ok L hss hsb hoa hob h₂ hh₂ hJ₂ hJ3₂ hsq₂)
    (Exec.seq fi (Exec.seq fs fp))
  have e₃ := (finish_relCT (sha3 := sha3) bs.progress (by rw [seedA, seedB]; exact bu.progress)
    (by rw [Exec.syms ep, Exec.syms es']; exact h₁.symbol) (by rw [Exec.syms fp, Exec.syms fs']; exact h₂.symbol)
    bs.flag (by rw [seedA, seedB]; exact bu.flag) (bs.keep.sp.trans (sp.trans bu.keep.sp.symm))
    _ _ _ _ _ _ ⟨rfl, rfl⟩ ef ff).1
  rw [← List.append_assoc, e₁, e₂, e₃, List.append_assoc]

end VG.Proof.MlKem.AArch64.Kem16P
