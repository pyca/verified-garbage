module

public import VerifiedGarbage.Impl.TripleDes.X86.Block
public import VerifiedGarbage.Proof.Framework.Bswap
public import VerifiedGarbage.Proof.Rc2.X86.KeySteps
public import VerifiedGarbage.Proof.TripleDes.X86.Sbox
public import VerifiedGarbage.TCB.Mem
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Rc2.X86.Save
import VerifiedGarbage.Proof.TripleDes.Bytes
import VerifiedGarbage.Proof.TripleDes.Permutation
meta import Lean.Elab.Tactic.Omega.Frontend

/-! ### `TripleDes.X86.Permutation`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.TripleDes.X86
open VG VG.Bitslice VG.X86 VG.X86.Straight VG.Impl.TripleDes.X86 VG.Proof.TripleDes.X86.Linear

def permutationCfg : Cfg := { base := .ebp, slots := 0, ext := .ebp, exts := 0 }
def permutationInputs (lo hi : Reg) : List (Reg × Nat) := [(lo, 0), (hi, 1)]
def permutationBits {m : Nat} (positions : Vector Nat m) (n srcSplit dstSplit start p : Nat) : List Nat :=
  if p < dstSplit ∧ start + p < m then
    let source := n - positions.getD (m - 1 - (start + p)) 1
    [if source < srcSplit then source else 32 + source - srcSplit]
  else []
def permutationOutputs {m : Nat} (positions : Vector Nat m) (n srcSplit dstSplit : Nat) (lo hi : Reg) :
    List (Reg × (Nat → List Nat)) :=
  [(lo, permutationBits positions n srcSplit dstSplit 0),
   (hi, permutationBits positions n srcSplit (m - dstSplit) dstSplit)]

theorem keyPermutation1_check :
    check (lanes 32 6) permutationCfg (linExt 2) (instrs keyPermutation1.lit)
      (linEnv (permutationInputs .esi .edi)) (linPost 6 (permutationOutputs Spec.TripleDes.pc1 64 32 28 .eax .ebx)) = true := by
  decide +kernel

theorem keyPermutation2_check :
    check (lanes 32 6) permutationCfg (linExt 2) (instrs keyPermutation2.lit)
      (linEnv (permutationInputs .edi .esi)) (linPost 6 (permutationOutputs Spec.TripleDes.pc2 56 28 32 .eax .ebx)) = true := by
  decide +kernel

def packedInput (n split : Nat) (lo hi : BitVec 32) : BitVec n :=
  ((hi.setWidth (n - split)) ++ lo.setWidth split).setWidth n

theorem packedInput_bit (n split : Nat) (lo hi : BitVec 32) (k : Nat)
    (hk : k < n) (hs : split ≤ n) :
    (packedInput n split lo hi).getLsbD k =
      if k < split then lo.getLsbD k else hi.getLsbD (k - split) := by
  simp only [packedInput, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  by_cases h : k < split
  · simp only [h, ite_true, decide_true, Bool.true_and]
  · have hb : k - split < n - split := by omega
    simp only [h, ite_false, hb, decide_true, Bool.true_and]

theorem permutationBits_ok {m n : Nat} (positions : Vector Nat m)
    (hn : 0 < n) (split width start : Nat)
    (hs : split ≤ n) (hlo : split ≤ 32) (hhi : n - split ≤ 32)
    (hw : width + start ≤ m)
    (bounds : ∀ k < m, 1 ≤ positions.getD k 1 ∧ positions.getD k 1 ≤ n)
    (lo hi : BitVec 32) (p : Nat) (hp : p < 32) :
    xorBits (fun i => if i = 0 then lo else hi)
      (permutationBits positions n split width start p) =
    (((Spec.TripleDes.permute positions (packedInput n split lo hi) >>> start).setWidth width).setWidth 32).getLsbD p := by
  simp only [BitVec.getLsbD_setWidth, hp, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
  by_cases hw' : p < width
  · have hm : start + p < m := by omega_using [hw, hw']
    simp only [hw', decide_true, Bool.true_and]
    have hk : m - 1 - (start + p) < m := by omega_using [hw, hw']
    obtain ⟨hb, ht⟩ := bounds _ hk
    have hn' : n - positions.getD (m - 1 - (start + p)) 1 < n := by omega_using [hn, hb]
    rw [VG.Proof.TripleDes.permute_bit positions _ hn _ hm, packedInput_bit _ _ _ _ _ hn' hs]
    simp only [permutationBits, hw', hm, and_self, ite_true, xorBits_cons, xorBits_nil, Bool.xor_false]
    let k := n - positions.getD (m - 1 - (start + p)) 1
    change bitOf (fun i => if i = 0 then lo else hi) (if k < split then k else 32 + k - split) =
      if k < split then lo.getLsbD k else hi.getLsbD (k - split)
    by_cases h : k < split
    · have h32 : k < 32 := by omega_using [hlo, h]
      simp only [h, ite_true, bitOf, Nat.div_eq_of_lt h32, Nat.mod_eq_of_lt h32]
    · have h32 : k - split < 32 := by change n - positions.getD (m - 1 - (start + p)) 1 < n at hn'; dsimp [k]; omega_using [hhi, hb]
      have he : 32 + k - split = 32 * 1 + (k - split) := by omega_using [h]
      simp only [h, ite_false, he, bitOf_word _ _ _ h32]
      rfl
  · simp only [hw', decide_false, Bool.false_and, permutationBits, false_and, ite_false, xorBits_nil]

theorem permutationCfg_ok (s : State) : Ok permutationCfg s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk; simp [permutationCfg] at hk
  · intro k hk; simp [permutationCfg] at hk
  · change (s.gpr .ebp).toNat + 4 * 0 ≤ 2 ^ 32
    have h := (s.gpr .ebp).isLt
    omega_using []
  · intro k hk; simp [permutationCfg] at hk

theorem fixedPermutation_ok {m n : Nat} (positions : Vector Nat m)
    (hn : 0 < n) (split dstSplit : Nat)
    (hs : split ≤ n) (hlo : split ≤ 32) (hhi : n - split ≤ 32) (hd : dstSplit ≤ m)
    (bounds : ∀ k < m, 1 ≤ positions.getD k 1 ∧ positions.getD k 1 ≤ n)
    (srcLo srcHi dstLo dstHi : Reg) (is : List Instr)
    (hchk : check (lanes 32 6) permutationCfg (linExt 2) is
      (linEnv (permutationInputs srcLo srcHi))
      (linPost 6 (permutationOutputs positions n split dstSplit dstLo dstHi)) = true)
    (hsp : (is.all fun op => op.dst != some .esp) = true) (s : State) :
    ∃ s', runBlock isa is s = some s' ∧
      s'.gpr dstLo = ((Spec.TripleDes.permute positions
        (packedInput n split (s.gpr srcLo) (s.gpr srcHi))).setWidth dstSplit).setWidth 32 ∧
      s'.gpr dstHi = ((Spec.TripleDes.permute positions
        (packedInput n split (s.gpr srcLo) (s.gpr srcHi)) >>> dstSplit).setWidth (m - dstSplit)).setWidth 32 ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.gpr .esp = s.gpr .esp ∧ s'.mem = s.mem ∧
      (∀ r, (is.all fun op => op.dst != some r) = true → s'.gpr r = s.gpr r) := by
  let W : Nat → BitVec 32 := fun i => if i = 0 then s.gpr srcLo else s.gpr srcHi
  obtain ⟨s', hs', out, rd, wr, keep, frame⟩ :=
    linear_ok hchk (permutationCfg_ok s) W (fun r i h => by
      simp only [permutationInputs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨by decide, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨by decide, rfl⟩)
      (fun j hj => by simp [permutationCfg] at hj)
  refine ⟨s', hs', ?_, ?_, rd, wr, ?_, ?_, keep⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro p hp
    have h := out dstLo (permutationBits positions n split dstSplit 0) (by simp [permutationOutputs]) p hp
    rw [h]
    have hbits := permutationBits_ok positions hn split dstSplit 0 hs hlo hhi (by omega_using [hd]) bounds (s.gpr srcLo) (s.gpr srcHi) p hp
    simpa only [BitVec.ushiftRight_zero] using hbits
  · apply BitVec.eq_of_getLsbD_eq
    intro p hp
    have h := out dstHi (permutationBits positions n split (m - dstSplit) dstSplit)
      (by simp [permutationOutputs]) p hp
    rw [h]
    exact permutationBits_ok positions hn split (m - dstSplit) dstSplit hs hlo hhi
      (by omega_using [hd]) bounds _ _ p hp
  · exact keep .esp hsp
  · funext a
    apply frame a
    intro r hr hc
    simp only [slotRegion, permutationCfg, List.mem_singleton] at hr
    subst r
    simp [Region.Contains] at hc

end VG.Proof.TripleDes.X86

end

end

@[expose] public section

namespace VG.Proof.TripleDes.X86
open VG VG.X86 VG.Spec.TripleDes

theorem decodeBlock_readW (m : Mem) (p : Addr) :
    decodeBlock (blockAt m p) = bswap (m.readW p 32) ++ bswap (m.readW (p + 4) 32) := by
  rw [VG.Proof.TripleDes.decodeBlock_cat, bswap_readW, bswap_readW]
  simp only [VG.Proof.TripleDes.catBlock, blockAt, Vector.getElem_ofFn,
    BitVec.add_assoc, BitVec.add_zero,
    show (1 : Addr) + 1 = 2 from by decide,
    show (2 : Addr) + 1 = 3 from by decide,
    show (4 : Addr) + 1 = 5 from by decide,
    show (5 : Addr) + 1 = 6 from by decide,
    show (6 : Addr) + 1 = 7 from by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega_arith
  rcases ranges with h | h | h | h | h | h | h | h <;>
    simp (disch := omega_arith) only [BitVec.getLsbD_append, ↓ite_eq_left, ↓ite_eq_right,
      Nat.sub_sub] <;> rfl

theorem packed28 (c d : BitVec 28) :
    packedInput 56 28 (d.setWidth 32) (c.setWidth 32) = c ++ d := by
  simp only [packedInput, BitVec.setWidth_setWidth_of_le _ (by decide : 28 ≤ 32),
    BitVec.setWidth_eq]

theorem byteRev64_byte (x : BitVec 64) (i : Nat) (hi : i < 8) :
    (byteRev64 x).extractLsb' (8 * i) 8 = (x >>> (8 * (7 - i))).setWidth 8 := by
  have cases8 : ∀ k < 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨
      k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by decide
  rcases cases8 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (disch := decide) only [byteRev64, extractLsb'_append_byte_hi,
    extractLsb'_append_byte_lo, Nat.reduceMul, Nat.reduceSub,
    BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.extractLsb'_eq_self]

theorem blockAt_writeW (m : Mem) (p : Addr) (x : BitVec 64) :
    blockAt (m.writeW p (byteRev64 x)) p = encodeBlock x := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, encodeBlock, Vector.getElem_ofFn, Mem.writeW, Mem.write,
    Mem.sub_ofNat_toNat p (by omega_arith : i < 2 ^ 64), BitVec.setWidth_eq,
    hi, ite_true]
  exact byteRev64_byte x i hi

theorem bswapPair (l r : BitVec 32) : bswap r ++ bswap l = byteRev64 (l ++ r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega_arith
  rcases ranges with h | h | h | h | h | h | h | h <;>
    simp (disch := omega_arith) only [bswap, byteRev64, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', ite_eq_left, ite_eq_right, Nat.sub_sub] <;>
    congr 2 <;> omega_arith

end VG.Proof.TripleDes.X86

end

/-! ## TripleDes.X86.WordStore -/

@[expose] public section

namespace VG.Proof.TripleDes.X86
open VG

theorem getLsbD_read (m : Mem) : ∀ (n : Nat) (a : Addr) (i : Nat), i < 8 * n →
    (m.read a n).getLsbD i = (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)
  | 0, _, _, h => absurd h (by omega_using [])
  | n + 1, a, i, h => by
    simp only [Mem.read, BitVec.getLsbD_append]
    by_cases hi : i < 8
    · simp [hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · simp only [hi, ite_false]
      rw [getLsbD_read m n (a + 1) (i - 8) (by omega_using [h, hi])]
      have e1 : (i - 8) / 8 = i / 8 - 1 := by omega_using []
      have e2 : (i - 8) % 8 = i % 8 := by omega_using [hi]
      rw [e1, e2]
      congr 2
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
      omega_using [hi]

theorem readW_pair (m : Mem) (p : Addr) :
    m.readW (p + 4) 32 ++ m.readW p 32 = m.readW p 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases hlo : i < 32
  · rw [ite_eq_left hlo]
    simp only [Mem.readW, BitVec.getLsbD_setWidth, hlo, hi, decide_true, Bool.true_and]
    rw [getLsbD_read m 4 p i (by omega_using [hlo]), getLsbD_read m 8 p i (by omega_using [hi])]
  · rw [ite_eq_right hlo]
    simp only [Mem.readW, BitVec.getLsbD_setWidth, hi,
      show i - 32 < 32 by omega_using [hi], decide_true, Bool.true_and]
    rw [getLsbD_read m 4 (p + 4) (i - 32) (by omega_using [hi]), getLsbD_read m 8 p i (by omega_using [hi])]
    have ha : 4 + (i - 32) / 8 = i / 8 := by omega_using [hlo]
    have hb : (i - 32) % 8 = i % 8 := by omega_using [hlo]
    rw [hb]
    exact congrArg (fun q => (m q).getLsbD (i % 8))
      ((VG.Offset.add_ofNat_add_ofNat p 4 ((i - 32) / 8)).trans
        (congrArg (fun j => p + BitVec.ofNat 64 j) ha))

theorem writeW_pair (m : Mem) (p : Addr) (lo hi : BitVec 32) :
    (m.writeW p lo).writeW (p + 4) hi = m.writeW p (hi ++ lo) := by
  funext a
  simp only [Mem.writeW, Mem.write, BitVec.setWidth_eq]
  by_cases hhi : (a - (p + 4)).toNat < 4
  · have he : (a - p).toNat = (a - (p + 4)).toNat + 4 := by bv_omega
    have hb : (a - p).toNat < 8 := by omega_using [hhi, he]
    rw [ite_eq_left hhi, ite_eq_left hb]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp (disch := omega_using []) only [ite_eq_right, he]
    apply congrArg (fun b => decide (i < 8) && b)
    apply congrArg hi.getLsbD
    omega_using []
  · rw [ite_eq_right hhi]
    by_cases hlo : (a - p).toNat < 4
    · have hb : (a - p).toNat < 8 := by omega_using [hlo]
      rw [ite_eq_left hlo, ite_eq_left hb]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi'
      simp (disch := omega_using [hlo, hi']) only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
        ite_eq_left]
    · have hb : ¬ (a - p).toNat < 8 := by bv_omega
      rw [ite_eq_right hlo, ite_eq_right hb]

end VG.Proof.TripleDes.X86

end

/-!
# Saving and restoring the caller's registers in the working space on x86 (32-bit)

`saveWithArg_ok`, `blockRestore_ok`: the code that Triple DES key expansion
starts and ends with (`Impl.TripleDes.X86.saveWithArg`, `blockRestore`).
-/

@[expose] public section

/-! ## `Save` -/

section

namespace VG.Proof.TripleDes.X86
open VG VG.X86 VG.X86.RegUpd VG.X86.Straight VG.Impl.TripleDes.X86
open VG.Proof.Rc2.X86 (addr32 Keep)

/-- The round-key pointer and the count of rounds left, words 4 and 5 of
the working space. -/
def roundKeyPtr (s : State) : BitVec 32 := s.mem.readW (wordAddr (s.gpr .edx) 4) 32
def roundCount (s : State) : BitVec 32 := s.mem.readW (wordAddr (s.gpr .edx) 5) 32

/-- The working space past the saved registers. -/
def workRegion (s : State) : Region := ⟨addr32 (s.gpr .edx) + BitVec.ofNat 64 16, 432⟩

theorem counter_ptr_sep (s : State) (fit : (s.gpr .edx).toNat + 512 ≤ 2 ^ 32) :
    Mem.Sep (wordAddr (s.gpr .edx) 5) 4 (wordAddr (s.gpr .edx) 4) 4 := by
  change Mem.Sep (addr (s.gpr .edx) 20) 4 (addr (s.gpr .edx) 16) 4
  rw [addr_eq (by omega_using [fit]), addr_eq (by omega_using [fit])]
  exact Offset.sep _ (by decide) (by decide) (by decide)

def savedReg (i : Nat) : Reg := savedRegs.getD i .ebp

def scratchArg (s : State) (slot : Nat) : BitVec 32 :=
  s.mem.readW (wordAddr (s.gpr .esp) slot) 32

def Saved (original current : State) : Prop :=
  ∀ i < 3, current.mem.readW (addr32 (current.gpr .edx) + BitVec.ofNat 64 (4 * i)) 32 =
    original.gpr (savedReg i)

structure SavePost (slot : Nat) (original current : State) : Prop where
  bp : current.gpr .edx = scratchArg original slot
  rd : current.rd = original.rd
  wr : current.wr = original.wr
  reg : ∀ r, r ≠ .eax → r ≠ .edx → current.gpr r = original.gpr r
  saved : Saved original current
  frame : Frame [⟨addr32 (scratchArg original slot), 16⟩] original.mem current.mem

theorem saveWithArg_ok (s : State) (slot : Nat)
    (harg : InRegions (s.rd ++ s.wr) (wordAddr (s.gpr .esp) slot) 4)
    (fit : (scratchArg s slot).toNat + 512 ≤ 2 ^ 32)
    (hw : ∀ i < 3, InRegions s.wr (addr32 (scratchArg s slot) + BitVec.ofNat 64 (4 * i)) 4) :
    WP isa (.block (saveWithArg slot)) s (SavePost slot s) := by
  have code : saveWithArg slot =
      (([.mov .eax (.mem (memOp .esp (4 * slot)))] : List Instr) ++
        VG.Proof.Rc2.X86.saveCode .eax savedReg 3) ++ [rr .edx .eax] := by
    unfold saveWithArg
    congr 1
  rw [code, WP.block_append_iff, WP.block_append_iff]
  let s₀ := s.setReg .eax (scratchArg s slot)
  have load : runBlock isa [.mov .eax (.mem (memOp .esp (4 * slot)))] s = some s₀ := by
    have he : exec (.mov .eax (.mem (memOp .esp (4 * slot)))) s = some s₀ := by
      simp only [exec, readSrc, State.load32, State.ea, memOp]
      change (if InRegions (s.rd ++ s.wr) (wordAddr (s.gpr .esp) slot) 4 then
        some (scratchArg s slot) else none).map (s.setReg .eax) = some s₀
      rw [ite_eq_left harg, Option.map_some]
    simp only [runBlock_cons, he, runStep_some, runBlock_nil]
  refine WP.of_runBlock ⟨s₀, load, ?_⟩
  have ptr₀ : s₀.gpr .eax = scratchArg s slot := gpr_setReg_self _ _ _
  have hw₀ : ∀ i < 3, InRegions s₀.wr (addr32 (s₀.gpr .eax) + BitVec.ofNat 64 (4 * i)) 4 := by
    rw [ptr₀]; exact hw
  apply WP.mono (VG.Proof.Rc2.X86.saveCode_ok s₀ .eax savedReg 3 (by decide)
    (by rw [ptr₀]; omega_using [fit]) hw₀)
  intro s₁ h₁
  refine WP.of_runBlock ⟨s₁.setReg .edx (s₁.gpr .eax), by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, rr, readSrc, Option.map_some], ?_⟩
  have ptr₁ : s₁.gpr .eax = scratchArg s slot := by rw [h₁.1]; exact ptr₀
  refine ⟨ptr₁, h₁.2.1, h₁.2.2.1, ?_, ?_, ?_⟩
  · intro r ha hb
    rw [gpr_setReg_of_ne _ _ hb, h₁.1, gpr_setReg_of_ne _ _ ha]
  · intro i hi
    rw [gpr_setReg_self, mem_setReg, ptr₁, h₁.2.2.2, ptr₀]
    rw [VG.Proof.Rc2.X86.saveMem_read _ _ _ 3 (by decide) i hi]
    have hr : savedReg i ≠ .eax := by
      have h : ∀ i < 3, savedReg i ≠ .eax := by decide
      exact h i hi
    exact gpr_setReg_of_ne _ _ hr
  · rw [mem_setReg, h₁.2.2.2, ptr₀]
    exact (VG.Proof.Rc2.X86.saveMem_frame _ _ _ 3 (by decide)).sub fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩

structure RestorePost (original origin current : State) : Prop where
  saved : ∀ r ∈ savedRegs, current.gpr r = original.gpr r
  mem : current.mem = origin.mem
  rd : current.rd = origin.rd
  wr : current.wr = origin.wr
  sp : current.gpr .esp = origin.gpr .esp
  ptr : current.gpr .eax = origin.gpr .edx

theorem blockRestore_ok (original s : State) (hsaved : Saved original s)
    (fit : (s.gpr .edx).toNat + 512 ≤ 2 ^ 32)
    (hread : ∀ i < 3, InRegions (s.rd ++ s.wr)
      (addr32 (s.gpr .edx) + BitVec.ofNat 64 (4 * i)) 4) :
    WP isa (.block blockRestore) s (RestorePost original s) := by
  have code : blockRestore = ([rr .eax .edx] : List Instr) ++
      VG.Proof.Rc2.X86.restoreCode .eax savedReg (List.range 3) := by
    unfold blockRestore
    congr 1
  rw [code, WP.block_append_iff]
  let s₀ := s.setReg .eax (s.gpr .edx)
  refine WP.of_runBlock ⟨s₀, by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, rr, readSrc, Option.map_some]
    rfl, ?_⟩
  have hptr : s₀.gpr .eax = s.gpr .edx := gpr_setReg_self _ _ _
  have hregs : (List.range 3).map savedReg = savedRegs := by decide
  have separate : ∀ i ∈ List.range 3, savedReg i ≠ .eax := by decide
  have h := VG.Proof.Rc2.X86.restoreCode_ok s₀ .eax savedReg (List.range 3)
    original.gpr (by rw [hptr]; omega_using [fit])
    (fun i hi => by have := List.mem_range.mp hi; omega_using [this]) separate
    (fun i hi => by rw [hptr]; exact hread i (List.mem_range.mp hi))
    (fun i hi => by rw [hptr]; exact hsaved i (List.mem_range.mp hi))
  rw [hregs] at h
  apply WP.mono h
  intro s₁ h₁
  exact ⟨h₁.1, h₁.2.mem, h₁.2.rd, h₁.2.wr,
    (h₁.2.reg .esp (by decide)).trans (gpr_setReg_of_ne s _ (by decide)),
    (h₁.2.reg .eax (by decide)).trans hptr⟩

theorem savedSlot_work_disjoint (s : State) (i : Nat) (hi : i < 3) :
    (⟨addr32 (s.gpr .edx) + BitVec.ofNat 64 (4 * i), 4⟩ : Region).Disjoint (workRegion s) :=
  Offset.disjoint _ (by omega_using [hi]) (by omega_using [hi]) (by decide)

theorem Saved.congr {original s t : State} (hs : Saved original s)
    (hbase : t.gpr .edx = s.gpr .edx) (hf : Frame [workRegion s] s.mem t.mem) :
    Saved original t := by
  intro i hi
  rw [hbase]
  have hm := hf.readW (a := addr32 (s.gpr .edx) + BitVec.ofNat 64 (4 * i)) (w := 32)
    (r := ⟨addr32 (s.gpr .edx) + BitVec.ofNat 64 (4 * i), 4⟩)
    (Region.contains_self _ _) (fun q hq => by
      obtain rfl := List.mem_singleton.mp hq
      exact savedSlot_work_disjoint s i hi) (by decide)
  exact hm.trans (hs i hi)

end VG.Proof.TripleDes.X86

end
