module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Dsa.Generation.Layout
public import VerifiedGarbage.Proof.Bignum.X86_64.PubSetup
public import VerifiedGarbage.Proof.Dsa.Generation.PDomain
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.HashPlan
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.PrimeCall
import VerifiedGarbage.Impl.RsaOaep.X86_64
import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Rsa.X86_64.Loops
import VerifiedGarbage.Proof.RsaKeyGen.Slots
import VerifiedGarbage.Proof.RsaKeyGen.Table
import VerifiedGarbage.Proof.Sha512.X86_64.Avx2Rolled.Lit
import VerifiedGarbage.Proof.Sha512.X86_64.Rolled.Lit
import VerifiedGarbage.Proof.Sha512.X86_64.ShaNi.Lit


/-! # Layout for native p construction and its saved generator exponent -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.Rsa.X86_64 VG.Proof.RsaOaep.X86_64 VG.Impl.RsaOaep.X86_64
open VG.Impl.Dsa.Generation.Layout

structure PConstructPlan where
  hash : HashPlan
  B : Addr
  Z : Nat
  len : Nat
  qb : List Byte
  width : len = 128 ∨ len = 256 ∨ len = 384
  base : hash.W 5 + BitVec.ofNat 64 arithmetic = B
  workspaceRoom : slot (len / 8) 16 ≤ Z
  qLength : qb.length = hash.len
  qPositive : 0 < Spec.Rsa.os2ip qb
  qFits : 2 * Spec.Rsa.os2ip qb < 2 ^ (64 * (len / 8))
  hashCount : hash.count = (8 * len - 1) / (8 * hash.len)
  hashRoom : len ≤ (hash.count + 1) * hash.len
  shapedSlot : hash.W 0 = off (hash.W 5) shaped
  shapedOutside : ∀ i < len, Z ≤ ofs B (off (off (hash.W 5) shaped) i)
  shapedHash : HashBufferSeparate hash.F hash.S (off (hash.W 5) shaped) len
  shapedInput : ∀ i < len, ∀ j < len,
    off (off hash.output ((hash.count + 1) * hash.len - len)) i ≠ off (off (hash.W 5) shaped) j
  frameHeaders : ∀ k < 37, ∀ j < 32,
    Mem.Sep (off hash.F (8 * k)) 8 (off B (8 * j)) 8
  frameOutside : ∀ k < 37, ∀ i < 8, Z ≤ ofs B (off (off hash.F (8 * k)) i)
  qHash : ∀ r ∈ ⟨off (hash.W 5) shaped, len⟩ :: hash.changed,
    (⟨off (hash.W 5) q, qb.length⟩ : Region).Disjoint r
  pOutside : ∀ i < len, Z ≤ ofs B (off (off (hash.W 5) p) i)
  exponentOutside : ∀ i < len, Z ≤ ofs B (off (off (hash.W 5) exponent) i)
  pExponent : ∀ i < len, ∀ j < len,
    off (off (hash.W 5) p) i ≠ off (off (hash.W 5) exponent) j
  frameArithmetic : ∀ r ∈ [⟨B, Z⟩, ⟨off (hash.W 5) p, len⟩, ⟨off (hash.W 5) exponent, len⟩],
    (⟨hash.F, frameBytes⟩ : Region).Disjoint r
  hashArithmetic : ∀ r ∈ [⟨B, Z⟩, ⟨off (hash.W 5) p, len⟩, ⟨off (hash.W 5) exponent, len⟩],
    (⟨hash.S, oRsa⟩ : Region).Disjoint r

def PConstructPlan.value (p : PConstructPlan) : Nat :=
  Spec.Dsa.pCandidate (8 * p.len) (8 * p.hash.len) (Spec.Rsa.os2ip p.qb) p.hash.seed p.hash.offset

def PConstructPlan.changed (p : PConstructPlan) : List Region :=
  (⟨off (p.hash.W 5) shaped, p.len⟩ :: p.hash.changed) ++
    [⟨p.B, p.Z⟩, ⟨off (p.hash.W 5) VG.Impl.Dsa.Generation.Layout.p, p.len⟩,
      ⟨off (p.hash.W 5) exponent, p.len⟩]

structure PConstructState (p : PConstructPlan) (H : Spec.Mgf1.Hash) (s : State) : Prop where
  hash : HashState p.hash H 0 s
  scratch : Scr s p.B p.Z
  qSource : Src s p.B p.Z (off (p.hash.W 5) q) p.qb
  shapedWrite : ∀ i < p.len, InRegions s.wr (off (off (p.hash.W 5) shaped) i) 1
  pWrite : ∀ i < p.len, InRegions s.wr (off (off (p.hash.W 5) VG.Impl.Dsa.Generation.Layout.p) i) 1
  exponentWrite : ∀ i < p.len, InRegions s.wr (off (off (p.hash.W 5) exponent) i) 1

end VG.Proof.Dsa.X86_64.Generation

end

/-! # Instantiate native primality for each full-width p candidate -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.RsaOaep.X86_64 VG.Impl.RsaOaep.X86_64 VG.Impl.Dsa.Generation.Layout

structure PPrimalityPlan where
  construct : PConstructPlan
  rand : List Byte
  rp : Addr
  size : construct.Z = arithmeticBytes
  tapePtr : construct.hash.W 13 = rp
  tapeLength : construct.hash.W 15 = BitVec.ofNat 64 rand.length
  randMax : rand.length < 2 ^ 64
  stackSize : 192 ≤ construct.hash.F.toNat
  stackSeparate : Region.Disjoint ⟨construct.B, construct.Z⟩ (below construct.hash.F 192)
  bufferSeparate : Region.Disjoint ⟨construct.B, construct.Z⟩ ⟨off (construct.hash.W 5) witness, construct.len⟩
  bufferOutside : ∀ i < construct.len, construct.Z ≤ ofs construct.B (off (off (construct.hash.W 5) witness) i)
  tapeBuffer : Region.Disjoint ⟨rp, rand.length⟩ ⟨off (construct.hash.W 5) witness, construct.len⟩
  tapeStack : Region.Disjoint ⟨rp, rand.length⟩ (below construct.hash.F 192)
  framePrime : ∀ r ∈ [⟨construct.B, arithmeticBytes⟩,
      ⟨off (construct.hash.W 5) witness, construct.len⟩, below construct.hash.F 192],
    (⟨construct.hash.F, frameBytes⟩ : Region).Disjoint r
  hashPrime : ∀ r ∈ [⟨construct.B, arithmeticBytes⟩,
      ⟨off (construct.hash.W 5) witness, construct.len⟩, below construct.hash.F 192],
    (⟨construct.hash.S, oRsa⟩ : Region).Disjoint r
  pPrime : ∀ r ∈ [⟨construct.B, arithmeticBytes⟩,
      ⟨off (construct.hash.W 5) witness, construct.len⟩, below construct.hash.F 192,
      ⟨construct.hash.F, frameBytes⟩],
    (⟨off (construct.hash.W 5) Impl.Dsa.Generation.Layout.p, construct.len⟩ : Region).Disjoint r
  exponentPrime : ∀ r ∈ [⟨construct.B, arithmeticBytes⟩,
      ⟨off (construct.hash.W 5) witness, construct.len⟩, below construct.hash.F 192,
      ⟨construct.hash.F, frameBytes⟩],
    (⟨off (construct.hash.W 5) exponent, construct.len⟩ : Region).Disjoint r
  tapeConstruct : ∀ r ∈ construct.changed, (⟨rp, rand.length⟩ : Region).Disjoint r
  arenaBound : (construct.hash.W 5).toNat + domainCheck ≤ 2 ^ 64
  tapeBound : rp.toNat + rand.length ≤ 2 ^ 64
  tapeArena : (⟨rp, rand.length⟩ : Region).Disjoint ⟨construct.hash.W 5, domainCheck⟩
  tapeFrame : (⟨rp, rand.length⟩ : Region).Disjoint ⟨construct.hash.F, frameBytes⟩
  arenaFrame : (⟨construct.hash.W 5, domainCheck⟩ : Region).Disjoint ⟨construct.hash.F, frameBytes⟩
  arenaStack : (⟨construct.hash.W 5, domainCheck⟩ : Region).Disjoint (below construct.hash.F 192)

def PPrimalityPlan.prime (p : PPrimalityPlan) (h : VG.Proof.Dsa.Generation.PDomain p.construct.len p.construct.value) : PrimeParams where
  B := p.construct.B
  p := off (p.construct.hash.W 5) witness
  rp := p.rp
  sp := p.construct.hash.F
  Z := p.construct.Z
  w := p.construct.len / 8
  N := p.construct.value
  len := p.construct.len
  drawBytes := p.construct.len
  checks := if p.construct.len ≤ 256 then 64 else 128
  rand := p.rand
  dims := by
    rw [p.size]
    rcases p.construct.width with hh | hh | hh <;> rw [hh] <;> constructor <;> decide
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
  stackSize := by have := p.stackSize; omega_using [this]
  stackSeparate := p.stackSeparate.sub_right (below_sub (by decide) (by decide))
  bufferSeparate := p.bufferSeparate
  bufferOutside := p.bufferOutside
  tapeBuffer := p.tapeBuffer
  tapeStack := p.tapeStack.sub_right (below_sub (by decide) (by decide))
  bufferStack := (p.arenaStack.sub_left (Offset.sub_base _
    (by rcases p.construct.width with hh | hh | hh <;> rw [hh] <;> decide))).sub_right
      (below_sub (by decide) (by decide))

def PPrimalityPlan.call (p : PPrimalityPlan) (h : VG.Proof.Dsa.Generation.PDomain p.construct.len p.construct.value) : PrimeCallPlan where
  prime := p.prime h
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
      exact hp }

def PPrimalityPlan.testWrites (p : PPrimalityPlan) : List Region :=
  [⟨p.construct.B, arithmeticBytes⟩,
    ⟨off (p.construct.hash.W 5) witness, p.construct.len⟩, below p.construct.hash.F 192,
    ⟨p.construct.hash.F, frameBytes⟩]

def PPrimalityPlan.changed (p : PPrimalityPlan) : List Region :=
  p.construct.changed ++ p.testWrites

def PPrimalityPlan.result (p : PPrimalityPlan) (used : Nat) : Option (Bool × List Byte) :=
  if p.construct.value < 2 ^ (8 * p.construct.len - 1) then some (false, p.rand.drop used)
  else Spec.Dsa.probablePrime p.construct.value (p.rand.drop used)

end VG.Proof.Dsa.X86_64.Generation
