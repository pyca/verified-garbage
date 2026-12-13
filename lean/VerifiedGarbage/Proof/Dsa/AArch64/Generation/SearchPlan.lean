module

public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.PConstructPlan
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.PrimeCall
public import VerifiedGarbage.Proof.Dsa.Generation.PDomain
import VerifiedGarbage.Proof.Dsa.AArch64.Generation.SourceFrame
import VerifiedGarbage.Proof.Dsa.Generation.Memory
import VerifiedGarbage.Proof.Framework.Omega


/-! # Instantiate native primality for each full-width p candidate -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.RsaOaep.AArch64 VG.Impl.RsaOaep.AArch64 VG.Impl.Dsa.Generation.Layout

structure PPrimalityPlan where
  construct : PConstructPlan
  rand : List Byte
  rp : Addr
  size : construct.Z = arithmeticBytes
  tapePtr : construct.hash.W 14 = rp
  tapeLength : construct.hash.W 15 = BitVec.ofNat 64 rand.length
  randMax : rand.length < 2 ^ 64
  bufferSeparate : Region.Disjoint ⟨construct.B, construct.Z⟩ ⟨VG.Proof.Bignum.off (construct.hash.W 5) witness, construct.len⟩
  bufferOutside : ∀ i < construct.len, construct.Z ≤ ofs construct.B (VG.Proof.Bignum.off (VG.Proof.Bignum.off (construct.hash.W 5) witness) i)
  tapeBuffer : Region.Disjoint ⟨rp, rand.length⟩ ⟨VG.Proof.Bignum.off (construct.hash.W 5) witness, construct.len⟩
  framePrime : ∀ r ∈ [⟨construct.B, arithmeticBytes⟩,
      ⟨VG.Proof.Bignum.off (construct.hash.W 5) witness, construct.len⟩],
    (⟨construct.hash.F, frameBytes⟩ : Region).Disjoint r
  hashPrime : ∀ r ∈ [⟨construct.B, arithmeticBytes⟩,
      ⟨VG.Proof.Bignum.off (construct.hash.W 5) witness, construct.len⟩],
    (⟨construct.hash.S, oRsa⟩ : Region).Disjoint r
  pPrime : ∀ r ∈ [⟨construct.B, arithmeticBytes⟩,
      ⟨VG.Proof.Bignum.off (construct.hash.W 5) witness, construct.len⟩,
      below construct.hash.F callStack, ⟨construct.hash.F, frameBytes⟩],
    (⟨VG.Proof.Bignum.off (construct.hash.W 5) Impl.Dsa.Generation.Layout.p, construct.len⟩ : Region).Disjoint r
  exponentPrime : ∀ r ∈ [⟨construct.B, arithmeticBytes⟩,
      ⟨VG.Proof.Bignum.off (construct.hash.W 5) witness, construct.len⟩,
      below construct.hash.F callStack, ⟨construct.hash.F, frameBytes⟩],
    (⟨VG.Proof.Bignum.off (construct.hash.W 5) exponent, construct.len⟩ : Region).Disjoint r
  tapeConstruct : ∀ r ∈ construct.changed, (⟨rp, rand.length⟩ : Region).Disjoint r
  hashStack : (⟨construct.hash.S, oRsa⟩ : Region).Disjoint (below construct.hash.F callStack)
  stackSize : callStack ≤ construct.hash.F.toNat
  arenaBound : (construct.hash.W 5).toNat + domainCheck ≤ 2 ^ 64
  tapeBound : rp.toNat + rand.length ≤ 2 ^ 64
  tapeArena : (⟨rp, rand.length⟩ : Region).Disjoint ⟨construct.hash.W 5, domainCheck⟩
  tapeFrame : (⟨rp, rand.length⟩ : Region).Disjoint ⟨construct.hash.F, frameBytes⟩
  tapeStack : (⟨rp, rand.length⟩ : Region).Disjoint (below construct.hash.F callStack)
  arenaFrame : (⟨construct.hash.W 5, domainCheck⟩ : Region).Disjoint ⟨construct.hash.F, frameBytes⟩
  arenaStack : (⟨construct.hash.W 5, domainCheck⟩ : Region).Disjoint (below construct.hash.F callStack)

def PPrimalityPlan.prime (p : PPrimalityPlan) (h : VG.Proof.Dsa.Generation.PDomain p.construct.len p.construct.value) : PrimeParams where
  B := p.construct.B
  p := VG.Proof.Bignum.off (p.construct.hash.W 5) witness
  rp := p.rp
  Z := p.construct.Z
  w := p.construct.len / 8
  N := p.construct.value
  len := p.construct.len
  drawBytes := p.construct.len
  checks := if p.construct.len ≤ 256 then 64 else 128
  rand := p.rand
  w4 := by rcases p.construct.width with hh | hh | hh <;> rw [hh] <;> decide
  w128 := by rcases p.construct.width with hh | hh | hh <;> rw [hh] <;> decide
  room := by rw [p.size]; rcases p.construct.width with hh | hh | hh <;> rw [hh] <;> decide
  len2 := by rcases p.construct.width with hh | hh | hh <;> omega_using [hh]
  lenDraw := Nat.le_refl _
  drawMax := by rcases p.construct.width with hh | hh | hh <;> omega_using [hh]
  drawMin := by rcases p.construct.width with hh | hh | hh <;> omega_using [hh]
  lenWords := by rcases p.construct.width with hh | hh | hh <;> rw [hh] <;> decide
  predBits := h.predBits
  drawWidth := h.draw
  odd := h.odd
  n3 := by have := h.large; omega_using [this]
  checksMax := by split <;> decide
  randMax := p.randMax
  bufferSeparate := p.bufferSeparate
  bufferOutside := p.bufferOutside
  tapeBuffer := p.tapeBuffer

def PPrimalityPlan.call (p : PPrimalityPlan) (h : VG.Proof.Dsa.Generation.PDomain p.construct.len p.construct.value) : PrimeCallPlan where
  prime := p.prime h
  F := p.construct.hash.F
  hash := p.construct.hash.S
  W := p.construct.hash.W
  bits := 8 * p.construct.len
  supported := by
    rcases p.construct.width with hh | hh | hh <;> rw [hh] <;> unfold ProbablePrime.Supported <;> decide
  len := by dsimp [PPrimalityPlan.prime]; omega_using []
  base := p.construct.base.symm
  witnessPtr := rfl
  tapePtr := p.tapePtr
  tapeLength := p.tapeLength
  geometry := {
    stackSize := p.stackSize
    arenaBound := p.arenaBound
    tapeBound := p.tapeBound
    tapeArena := p.tapeArena
    tapeFrame := p.tapeFrame
    tapeStack := p.tapeStack
    arenaFrame := p.arenaFrame
    arenaStack := p.arenaStack
    hashTest := by
      have hlen : 8 * p.construct.len / 8 = p.construct.len := by omega_using []
      have hp := p.hashPrime
      rw [← p.construct.base] at hp
      rw [hlen]
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp _ List.mem_cons_self
      · exact hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact p.hashStack }

def PPrimalityPlan.testWrites (p : PPrimalityPlan) : List Region :=
  [⟨p.construct.B, arithmeticBytes⟩,
    ⟨VG.Proof.Bignum.off (p.construct.hash.W 5) witness, p.construct.len⟩,
    below p.construct.hash.F callStack, ⟨p.construct.hash.F, frameBytes⟩]

def PPrimalityPlan.changed (p : PPrimalityPlan) : List Region :=
  p.construct.changed ++ p.testWrites

def PPrimalityPlan.result (p : PPrimalityPlan) (used : Nat) : Option (Bool × List Byte) :=
  if p.construct.value < 2 ^ (8 * p.construct.len - 1) then some (false, p.rand.drop used)
  else Spec.Dsa.probablePrime p.construct.value (p.rand.drop used)

end VG.Proof.Dsa.AArch64.Generation

end

/-! # Persistent memory for the bounded p search -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.RsaOaep.AArch64 VG.Impl.RsaOaep.AArch64 VG.Impl.Dsa.Generation.Layout

def searchSlots : List Nat := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 26]

def searchWrites (p : PPrimalityPlan) (C : Addr) : List Region :=
  ⟨C, 24⟩ :: ⟨p.construct.hash.F, frameBytes⟩ :: p.changed

structure SearchPlan where
  attempt : PPrimalityPlan
  C : Addr
  controlBase : attempt.construct.hash.W 5 + BitVec.ofNat 64 control = C
  controlSeparate : ∀ r ∈ ⟨attempt.construct.hash.F, frameBytes⟩ :: attempt.changed,
    (⟨C, 24⟩ : Region).Disjoint r
  frameControl : (⟨attempt.construct.hash.F, frameBytes⟩ : Region).Disjoint ⟨C, 24⟩
  hashControl : (⟨attempt.construct.hash.S, oRsa⟩ : Region).Disjoint ⟨C, 24⟩
  pControl : (⟨VG.Proof.Bignum.off (attempt.construct.hash.W 5) p, attempt.construct.len⟩ : Region).Disjoint ⟨C, 24⟩
  exponentControl : (⟨VG.Proof.Bignum.off (attempt.construct.hash.W 5) exponent, attempt.construct.len⟩ : Region).Disjoint ⟨C, 24⟩
  seedSeparate : ∀ r ∈ searchWrites attempt C,
    (⟨attempt.construct.hash.seedPtr, attempt.construct.hash.len⟩ : Region).Disjoint r
  qSeparate : ∀ r ∈ searchWrites attempt C,
    (⟨VG.Proof.Bignum.off (attempt.construct.hash.W 5) q, attempt.construct.qb.length⟩ : Region).Disjoint r
  tapeSeparate : ∀ r ∈ searchWrites attempt C,
    (⟨attempt.rp, attempt.rand.length⟩ : Region).Disjoint r

structure SearchMemory (p : SearchPlan) (W : Nat → BitVec 64) (s : State) : Prop where
  layout : Lay s p.attempt.construct.hash.F p.attempt.construct.hash.S
  rep : ∃ V, Rep s.mem p.attempt.construct.hash.F p.attempt.construct.hash.S V W
  slots : ∀ k ∈ searchSlots, W k = p.attempt.construct.hash.W k
  label : LabAt s p.attempt.construct.hash.F p.attempt.construct.hash.S
    p.attempt.construct.hash.W p.attempt.construct.hash.wrapped p.attempt.construct.hash.len
  seedRead : ∀ i < p.attempt.construct.hash.len,
    InRegions (s.rd ++ s.wr) (VG.Proof.Bignum.off p.attempt.construct.hash.seedPtr i) 1
  wrappedWrite : ∀ i < p.attempt.construct.hash.len,
    InRegions s.wr (VG.Proof.Bignum.off p.attempt.construct.hash.wrapped i) 1
  hashWrite : ∀ i < (p.attempt.construct.hash.count + 1) * p.attempt.construct.hash.len,
    InRegions s.wr (VG.Proof.Bignum.off p.attempt.construct.hash.output i) 1
  seed : Spec.Rsa.bytesAt s.mem p.attempt.construct.hash.seedPtr p.attempt.construct.hash.len =
    p.attempt.construct.hash.seed
  scratch : Scr s p.attempt.construct.B p.attempt.construct.Z
  qSource : Src s p.attempt.construct.B p.attempt.construct.Z
    (VG.Proof.Bignum.off (p.attempt.construct.hash.W 5) q) p.attempt.construct.qb
  tape : Src s p.attempt.construct.B p.attempt.construct.Z p.attempt.rp p.attempt.rand
  shapedWrite : ∀ i < p.attempt.construct.len,
    InRegions s.wr (VG.Proof.Bignum.off (VG.Proof.Bignum.off (p.attempt.construct.hash.W 5) shaped) i) 1
  pWrite : ∀ i < p.attempt.construct.len,
    InRegions s.wr (VG.Proof.Bignum.off (VG.Proof.Bignum.off (p.attempt.construct.hash.W 5) Impl.Dsa.Generation.Layout.p) i) 1
  exponentWrite : ∀ i < p.attempt.construct.len,
    InRegions s.wr (VG.Proof.Bignum.off (VG.Proof.Bignum.off (p.attempt.construct.hash.W 5) exponent) i) 1
  witnessWrite : ∀ i < p.attempt.construct.len,
    InRegions s.wr (VG.Proof.Bignum.off (VG.Proof.Bignum.off (p.attempt.construct.hash.W 5) witness) i) 1
  arena : Scr s (p.attempt.construct.hash.W 5) domainCheck
  tapeCover : Covers [⟨p.attempt.rp, p.attempt.rand.length⟩] (s.rd ++ s.wr)

theorem SearchMemory.frame {p : SearchPlan} {W W' : Nat → BitVec 64} {s t : State}
    (h : SearchMemory p W s) (L : Lay t p.attempt.construct.hash.F p.attempt.construct.hash.S)
    (R : ∃ V, Rep t.mem p.attempt.construct.hash.F p.attempt.construct.hash.S V W')
    (hw : ∀ k ∈ searchSlots, W' k = W k)
    (hf : Frame (searchWrites p.attempt p.C) s.mem t.mem) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) :
    SearchMemory p W' t where
  layout := L
  rep := R
  slots k hk := (hw k hk).trans (h.slots k hk)
  label := h.label.congr hrd hwr rfl rfl
  seedRead i hi := by rw [hrd, hwr]; exact h.seedRead i hi
  wrappedWrite i hi := by rw [hwr]; exact h.wrappedWrite i hi
  hashWrite i hi := by rw [hwr]; exact h.hashWrite i hi
  seed := by
    rw [VG.Proof.Dsa.Generation.frame_bytesAt hf p.seedSeparate (by
      rcases p.attempt.construct.hash.width with hh | hh <;> omega_using [hh])]
    exact h.seed
  scratch := h.scratch.congr hwr
  qSource := source_of_frame h.qSource hf p.qSeparate (by
    rw [p.attempt.construct.qLength]
    rcases p.attempt.construct.hash.width with hh | hh <;> omega_using [hh]) hrd hwr
  tape := source_of_frame h.tape hf p.tapeSeparate p.attempt.randMax hrd hwr
  shapedWrite i hi := by rw [hwr]; exact h.shapedWrite i hi
  pWrite i hi := by rw [hwr]; exact h.pWrite i hi
  exponentWrite i hi := by rw [hwr]; exact h.exponentWrite i hi
  witnessWrite i hi := by rw [hwr]; exact h.witnessWrite i hi
  arena := h.arena.congr hwr
  tapeCover := by rw [hrd, hwr]; exact h.tapeCover

end VG.Proof.Dsa.AArch64.Generation
