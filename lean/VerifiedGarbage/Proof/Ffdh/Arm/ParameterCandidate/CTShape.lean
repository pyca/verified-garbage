module

public import VerifiedGarbage.Impl.Ffdh.Arm.ParameterCandidate
public import VerifiedGarbage.Proof.Bignum.Arm.CopyBytes
public import VerifiedGarbage.Proof.Bignum.Arm.RoundState
public import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.CTBase
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CTResult
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateParams
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidatePhaseMath
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.LimitedParams
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.PhaseFrame
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.SavedFrame
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.WitnessEnd
public import VerifiedGarbage.Proof.Ffdh.ParameterCandidate.ShapeOctets
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.MillerRabin.Arm.Backend
public import VerifiedGarbage.Proof.X25519.Arm.Instr
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.TCB.Arm.Isa
import VerifiedGarbage.Proof.Bignum.Arm.CopyRegion
import VerifiedGarbage.Proof.Bignum.Arm.PcDimensions
import VerifiedGarbage.Proof.Bignum.Arm.Stack
import VerifiedGarbage.Proof.Bignum.Arm.StackCT
import VerifiedGarbage.Proof.Bignum.Arm.StackOnlyCT
import VerifiedGarbage.Proof.Bignum.Arm.Workspace
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Dsa.PackedBytes
import VerifiedGarbage.Proof.Ffdh.Arm.Block
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CTExponentLoop
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CTPieces
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateBuffers
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateFrame
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateMemory
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidatePhaseFrame
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.PhaseRun
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.WriteBytes


/-! ### `Ffdh.Arm.ParameterCandidate.ShapeContext`, which this module and modules that import it used -/

section

/-! Buffer and frame facts for copying and shaping a parameter candidate. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.X25519.Arm

def shapeValues (dst src : BitVec 32) (n bits : Nat) : Nat → BitVec 32
  | 4 => dst
  | 12 => BitVec.ofNat 32 n
  | 16 => src
  | 24 => BitVec.ofNat 32 bits
  | _ => 0

def shapeSlots : List Nat := [4, 12, 16, 24]

structure ShapeContext (dst src : BitVec 32) (bs : List Byte) (bits : Nat) (s : State) : Prop where
  frame : SavedFrame (shapeValues dst src bs.length bits) shapeSlots s
  minBits : 9 ≤ bits
  maxBits : bits ≤ 8192
  length : bs.length = (bits + 7) / 8
  sourceFits : src.toNat + bs.length ≤ 2 ^ 32
  destFits : dst.toNat + bs.length ≤ 2 ^ 32
  read : InRegions (s.rd ++ s.wr) (State.addr src) bs.length
  write : InRegions s.wr (State.addr dst) bs.length
  buffers : (⟨State.addr src, bs.length⟩ : Region).Disjoint ⟨State.addr dst, bs.length⟩
  stack : (⟨State.addr dst, bs.length⟩ : Region).Disjoint ⟨State.addr s.sp, 72⟩
  bytes : Spec.Rsa.bytesAt s.mem (State.addr src) bs.length = bs

theorem shapeSlots_bound {d : Nat} (member : d ∈ shapeSlots) : d + 4 ≤ 72 := by
  simp only [shapeSlots, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide

theorem ShapeContext.size {dst src : BitVec 32} {bs : List Byte} {bits : Nat} {s : State}
    (h : ShapeContext dst src bs bits s) : 2 ≤ bs.length ∧ bs.length ≤ 1024 := by
  have := h.length
  have := h.minBits
  have := h.maxBits
  omega_arith

theorem ShapeContext.byte {dst src : BitVec 32} {bs : List Byte} {bits : Nat} {s : State}
    (h : ShapeContext dst src bs bits s) {i : Nat} (bound : i < bs.length) :
    s.mem (State.addr (src + BitVec.ofNat 32 i)) = bs[i]?.getD 0 := by
  have value := congrArg (fun l : List Byte => l[i]?) h.bytes
  rw [VG.Arm.addr_add (by have := h.sourceFits; omega_using [bound, this])]
  simpa only [Spec.Rsa.bytesAt, List.getElem?_map, List.getElem?_range bound,
    Option.map_some, List.getElem?_eq_getElem bound, Option.getD_some, Option.some.injEq] using value

theorem ShapeContext.copyCtx {dst src : BitVec 32} {bs : List Byte} {bits : Nat} {s : State}
    (h : ShapeContext dst src bs bits s) : VG.Proof.Bignum.Arm.CopyCtx s src dst bs.length := by
  exact VG.Proof.Bignum.Arm.copyCtx_of_regions s src dst (by have := h.size; omega_using [this])
    h.sourceFits h.destFits h.read h.write h.buffers

theorem ShapeContext.writeByte {dst src : BitVec 32} {bs : List Byte} {bits : Nat} {s : State}
    (h : ShapeContext dst src bs bits s) {i : Nat} (bound : i < bs.length) :
    InRegions s.wr (State.addr (dst + BitVec.ofNat 32 i)) 1 := h.copyCtx.writable i bound

theorem ShapeContext.readByte {dst src : BitVec 32} {bs : List Byte} {bits : Nat} {s : State}
    (h : ShapeContext dst src bs bits s) {i : Nat} (bound : i < bs.length) :
    InRegions (s.rd ++ s.wr) (State.addr (dst + BitVec.ofNat 32 i)) 1 := by
  obtain ⟨r, member, contains⟩ := h.writeByte bound
  exact ⟨r, List.mem_append_right _ member, contains⟩

theorem ShapeContext.containsByte {dst src : BitVec 32} {bs : List Byte} {bits : Nat} {s : State}
    (h : ShapeContext dst src bs bits s) {i : Nat} (bound : i < bs.length) :
    (⟨State.addr dst, bs.length⟩ : Region).Contains (State.addr (dst + BitVec.ofNat 32 i)) 1 := by
  rw [VG.Arm.addr_add (by have := h.destFits; omega_using [bound, this])]
  exact Offset.contains_base _ (by omega_using [bound]) (by have := h.size; omega_using [bound, this])

theorem ShapeContext.after_output {dst src : BitVec 32} {bs : List Byte} {bits : Nat} {s t : State}
    {rs : List Reg} (h : ShapeContext dst src bs bits s)
    (frame : Frame [⟨State.addr dst, bs.length⟩] s.mem t.mem) (rest : Rest rs s t) :
    ShapeContext dst src bs bits t := by
  refine ⟨h.frame.after_output (fun _ hd => shapeSlots_bound hd) frame rest h.stack,
    h.minBits, h.maxBits, h.length, h.sourceFits, h.destFits, ?_, ?_, h.buffers, ?_, ?_⟩
  · rw [rest.rd, rest.wr]
    exact h.read
  · rw [rest.wr]
    exact h.write
  · rw [rest.sp]
    exact h.stack
  · rw [VG.Proof.Bignum.Arm.rsa_bytes_frame frame (by have := h.size; omega_using [this])
      (by intro r hr; rw [List.mem_singleton] at hr; subst r; exact h.buffers)]
    exact h.bytes

theorem ShapeContext.after_memory {dst src : BitVec 32} {bs : List Byte} {bits : Nat} {s t : State}
    {rs : List Reg} (h : ShapeContext dst src bs bits s) (memory : t.mem = s.mem) (rest : Rest rs s t) :
    ShapeContext dst src bs bits t := by
  have frame : Frame [⟨State.addr dst, bs.length⟩] s.mem t.mem := by
    rw [memory]
    exact Frame.refl _ _
  exact h.after_output frame rest

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! ### `Ffdh.Arm.ParameterCandidate.ShapeTop`, which the modules that import this one used -/

section

/-! ### `Ffdh.Arm.ParameterCandidate.ShapeFirst`, which only this module used -/

section

/-! ### `Ffdh.Arm.ParameterCandidate.ShapeBits`, which only this module used -/

section

/-! Native 32-bit mask construction implements the shared first-octet
shaping rule, including an exact byte boundary. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG

private theorem topMask_nat (x j : Nat) :
    x % 2 ^ (j + 1) ||| 2 ^ j = x % 2 ^ j + 2 ^ j := by
  rw [← Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt x (Nat.two_pow_pos j))]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  by_cases same : i = j
  · simp [same]
  · have cut : (i < j + 1) = (i < j) := propext (by omega_using [same])
    simp only [cut]

theorem topMask_byte (b : Byte) {j : Nat} (bound : j < 8) :
    (((b.setWidth 32 &&& BitVec.ofNat 32 (2 ^ (j + 1) - 1)) |||
      BitVec.ofNat 32 (2 ^ j)).setWidth 8) = VG.Proof.Ffdh.ParameterCandidate.topByte j b := by
  have high : 2 ^ j < 256 := Nat.pow_lt_pow_right (by decide) bound
  have full : 2 ^ (j + 1) ≤ 256 := Nat.pow_le_pow_right (n := 2) (i := j + 1) (j := 8) (by decide) (by omega_using [bound])
  have byte := b.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_and,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_using [] : b.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega_using [full] : 2 ^ (j + 1) - 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega_using [high] : 2 ^ j < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod,
    topMask_nat, VG.Proof.Ffdh.ParameterCandidate.topByte_value bound]
  apply Nat.mod_eq_of_lt
  have lo := Nat.mod_lt b.toNat (Nat.two_pow_pos j)
  have pow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  omega

theorem maskTopWord {j : Nat} (bound : j < 8) :
    (BitVec.ofNat 32 (2 ^ (j + 1) - 1) >>> 1) + 1 = BitVec.ofNat 32 (2 ^ j) := by
  have full : 2 ^ (j + 1) ≤ 256 := Nat.pow_le_pow_right (n := 2) (i := j + 1) (j := 8) (by decide) (by omega_using [bound])
  have pow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  have positive := Nat.two_pow_pos j
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega_using [full] : 2 ^ (j + 1) - 1 < 2 ^ 32), BitVec.toNat_ofNat]
  have half : (2 ^ (j + 1) - 1) / 2 ^ 1 + 1 = 2 ^ j := by omega_using [positive]
  rw [half]

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! Apply the generated mask and high bit to the candidate's first octet. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Ffdh.Arm
open VG.Proof.X25519.Arm (Rest)

theorem shapeFirst_ok (s : State) (dst : BitVec 32) {j : Nat} (bound : j < 8)
    (slotRead : InRegions (s.rd ++ s.wr) (State.addr (s.sp + 4)) 4)
    (slot : s.mem.readW (State.addr (s.sp + 4)) 32 = dst)
    (read : InRegions (s.rd ++ s.wr) (State.addr dst) 1)
    (write : InRegions s.wr (State.addr dst) 1)
    (mask : s.gpr .r7 = BitVec.ofNat 32 (2 ^ (j + 1) - 1)) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeFirst) s fun t =>
      (t.gpr .r4 = dst ∧ t.mem = s.mem.writeW (State.addr dst)
        (VG.Proof.Ffdh.ParameterCandidate.topByte j (s.mem (State.addr dst)))) ∧
        Rest [.r3, .r4, .r9] s t := by
  refine withRest_all [.r3, .r4, .r9] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.shapeFirst
  ffrun [show (4#32) = (4 : BitVec 32) from rfl, BitVec.add_zero,
    slotRead, slot, read, write, mask, maskTopWord bound, topMask_byte _ bound]

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! First-octet shaping preserves all other copied bytes and saved arguments. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.X25519.Arm

theorem shapeTop_ok (s : State) {dst src : BitVec 32} {bs : List Byte} {bits j : Nat}
    (h : ShapeContext dst src bs bits s) (bound : j < 8)
    (copied : ∀ i < bs.length, s.mem (State.addr (dst + BitVec.ofNat 32 i)) = bs[i]?.getD 0)
    (mask : s.gpr .r7 = BitVec.ofNat 32 (2 ^ (j + 1) - 1)) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeFirst) s fun t =>
      ShapeContext dst src bs bits t ∧ t.gpr .r4 = dst ∧
      (∀ i < bs.length, t.mem (State.addr (dst + BitVec.ofNat 32 i)) =
        (VG.Proof.Ffdh.ParameterCandidate.topCut bs j).getD i 0) ∧
      Frame [⟨State.addr dst, bs.length⟩] s.mem t.mem ∧ Rest [.r3, .r4, .r9] s t := by
  have positive : 0 < bs.length := by have := h.size; omega_using [this]
  have read := h.readByte (i := 0) positive
  have write := h.writeByte (i := 0) positive
  simp only [BitVec.add_zero] at read write
  refine WP.mono (shapeFirst_ok s dst bound (h.frame.read (d := 4) (by decide))
    (h.frame.saved 4 (by decide)) read write mask) ?_
  rintro t ⟨⟨ptr, mem⟩, rest⟩
  have contains := h.containsByte (i := 0) positive
  simp only [BitVec.add_zero] at contains
  have frame : Frame [⟨State.addr dst, bs.length⟩] s.mem t.mem := by
    rw [mem]
    exact (Frame.refl _ _).writeW (by simp) _ contains
  refine ⟨h.after_output frame rest, ptr, ?_, frame, rest⟩
  intro i hi
  rw [mem, VG.WriteBytes.writeW8_apply, VG.Proof.Ffdh.ParameterCandidate.topCut_getD]
  by_cases first : i = 0
  · subst i
    simp only [BitVec.add_zero, ite_true]
    have byte := copied 0 positive
    simp only [BitVec.add_zero] at byte
    rw [byte]
    rfl
  · have different : State.addr (dst + BitVec.ofNat 32 i) ≠ State.addr dst := by
      intro same
      have eq := h.copyCtx.distinct i hi 0 positive (by simpa using same)
      exact first eq
    rw [ite_eq_right different, ite_eq_right first]
    exact copied i hi

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! ### `Ffdh.Arm.ParameterCandidate.ShapeMasks`, which the modules that import this one used -/

section

/-! ### `Ffdh.Arm.ParameterCandidate.Mask`, which only this module used -/

section

/-! The same native mask loop covers partial bytes and full 32-bit limbs. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm
open VG.Proof.Ffdh.Arm
open VG.Proof.X25519.Arm (Rest ofNat_beq_zero)

theorem maskStep_ok (s : State) {n i : Nat} (bound : n ≤ 32) (more : i < n)
    (mask : s.gpr .r7 = BitVec.ofNat 32 (2 ^ i - 1))
    (count : s.gpr .r6 = BitVec.ofNat 32 (n - i)) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterCandidate.maskStep) s fun t =>
      (t.gpr .r7 = BitVec.ofNat 32 (2 ^ (i + 1) - 1) ∧
        t.gpr .r6 = BitVec.ofNat 32 (n - (i + 1)) ∧
        t.z = decide (i + 1 = n) ∧ t.mem = s.mem) ∧ Rest [.r6, .r7] s t := by
  have inc : BitVec.ofNat 32 (2 ^ i - 1) + BitVec.ofNat 32 (2 ^ i - 1) + 1 =
      BitVec.ofNat 32 (2 ^ (i + 1) - 1) := by
    change BitVec.ofNat 32 (2 ^ i - 1) + BitVec.ofNat 32 (2 ^ i - 1) + BitVec.ofNat 32 1 = _
    rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    congr 1
    have positive := Nat.two_pow_pos i
    rw [Nat.pow_succ]
    omega_using [positive]
  have dec : BitVec.ofNat 32 (n - i) - 1 = BitVec.ofNat 32 (n - (i + 1)) := by
    change BitVec.ofNat 32 (n - i) - BitVec.ofNat 32 1 = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [more])]
    congr 1
  have zero : (BitVec.ofNat 32 (n - (i + 1)) == (0 : BitVec 32)) = decide (i + 1 = n) := by
    rw [ofNat_beq_zero (k := n - (i + 1)) (by omega_using [bound])]
    simp only [show n - (i + 1) = 0 ↔ i + 1 = n by omega_using [more]]
  refine withRest_all [.r6, .r7] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.maskStep
  ffrun [mask, count, inc, dec, zero]

/-- Construct a low-bit mask without a shift by the register width. -/
theorem maskLoop_ok (s : State) {n : Nat} (positive : 0 < n) (bound : n ≤ 32)
    (mask : s.gpr .r7 = 0) (count : s.gpr .r6 = BitVec.ofNat 32 n) :
    WP isa (.loop (.block VG.Impl.Ffdh.Arm.ParameterCandidate.maskStep) .ne) s fun t =>
      t.gpr .r7 = BitVec.ofNat 32 (2 ^ n - 1) ∧
      t.gpr .r6 = 0 ∧ t.mem = s.mem ∧ Rest [.r6, .r7] s t := by
  let inv := fun k t => ∃ i, i + k = n ∧ 0 < k ∧
    t.gpr .r7 = BitVec.ofNat 32 (2 ^ i - 1) ∧
    t.gpr .r6 = BitVec.ofNat 32 (n - i) ∧ t.mem = s.mem ∧ Rest [.r6, .r7] s t
  refine WP.loop (M := isa) inv ?_ n s ?_
  · intro k t h
    obtain ⟨i, hik, hk, hm, hc, mem, rest⟩ := h
    refine WP.mono (maskStep_ok t bound (by omega_using [hik, hk]) hm hc) ?_
    rintro u ⟨⟨um, uc, uz, umem⟩, ur⟩
    by_cases last : i + 1 = n
    · left
      refine ⟨?_, ?_⟩
      · change some (!u.z) = some false
        simp only [uz, last, decide_true, Bool.not_true]
      · exact ⟨last ▸ um, by simpa [last] using uc,
          umem.trans mem, rest.trans ur⟩
    · right
      refine ⟨?_, k - 1, by omega_using [hk], i + 1, by omega_using [hik, hk], by omega_using [hik, hk, last],
        um, uc, umem.trans mem, rest.trans ur⟩
      change some (!u.z) = some true
      simp only [uz, last, decide_false, Bool.not_false]
  · exact ⟨0, by omega_using [], positive, by simpa using mask,
      by simpa using count, rfl, Rest.refl _ _⟩

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! Derive the first-byte mask from the public bit length. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Ffdh.Arm
open VG.Proof.X25519.Arm (Rest)

theorem maskCount (bits : Nat) (positive : 0 < bits) (fits : bits < 2 ^ 32) :
    ((BitVec.ofNat 32 bits - 1) &&& 7) + 1 = BitVec.ofNat 32 ((bits - 1) % 8 + 1) := by
  change ((BitVec.ofNat 32 bits - BitVec.ofNat 32 1) &&& 7) + 1 = _
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) positive]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_using [fits] : bits - 1 < 2 ^ 32)]
  change ((bits - 1 &&& (2 ^ 3 - 1)) + 1) % 2 ^ 32 = (((bits - 1) % 8 + 1) % 2 ^ 32)
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem shapeMaskHead_ok (s : State) {bits : Nat} (positive : 0 < bits) (fits : bits < 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (State.addr (s.sp + 24)) 4)
    (value : s.mem.readW (State.addr (s.sp + 24)) 32 = BitVec.ofNat 32 bits) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMaskHead) s fun t =>
      (t.gpr .r6 = BitVec.ofNat 32 ((bits - 1) % 8 + 1) ∧ t.gpr .r7 = 0 ∧ t.mem = s.mem) ∧
        Rest [.r6, .r7] s t := by
  refine withRest_all [.r6, .r7] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMaskHead
  ffrun [show (24#32) = (24 : BitVec 32) from rfl, read, value, maskCount bits positive fits]

theorem shapeMasks_ok (s : State) {bits : Nat} (positive : 0 < bits) (fits : bits < 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (State.addr (s.sp + 24)) 4)
    (value : s.mem.readW (State.addr (s.sp + 24)) 32 = BitVec.ofNat 32 bits) :
    WP isa VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMasks s fun t =>
      t.gpr .r7 = BitVec.ofNat 32 (2 ^ ((bits - 1) % 8 + 1) - 1) ∧ t.mem = s.mem ∧
        Rest [.r6, .r7] s t := by
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMasks
  refine WP.seq (WP.mono (shapeMaskHead_ok s positive fits read value) ?_)
  rintro u ⟨⟨count, mask, mem⟩, rest⟩
  have small := Nat.mod_lt (bits - 1) (by decide : 0 < 8)
  refine WP.mono (maskLoop_ok u (by omega_using []) (by omega_using []) mask count) ?_
  rintro t ⟨result, _, memory, keep⟩
  exact ⟨result, memory.trans mem, rest.trans keep⟩

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! ### `Ffdh.Arm.ParameterCandidate.ShapeCopy`, which the modules that import this one used -/

section

/-! ### `Ffdh.Arm.ParameterCandidate.ShapeCopyHead`, which this module and modules that import it used -/

section

/-! Load the common RSA byte-copy routine's native arguments. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Ffdh.Arm
open VG.Proof.X25519.Arm (Rest)

theorem shapeCopyHead_ok (s : State) {dst src : BitVec 32} {bs : List Byte} {bits : Nat}
    (h : ShapeContext dst src bs bits s) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeCopyHead) s fun t =>
      (t.gpr .r0 = dst ∧ t.gpr .r1 = src ∧ t.gpr .lr = BitVec.ofNat 32 bs.length ∧ t.mem = s.mem) ∧
        Rest [.r0, .r1, .lr] s t := by
  refine withRest_all [.r0, .r1, .lr] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.shapeCopyHead
  ffrun [h.frame.read (d := 4) (by decide), h.frame.read (d := 12) (by decide),
    h.frame.read (d := 16) (by decide), h.frame.saved 4 (by decide),
    h.frame.saved 12 (by decide), h.frame.saved 16 (by decide), shapeValues]

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! Reuse RSA's verified disjoint-buffer copy for the candidate tape prefix. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.X25519.Arm VG.Proof.Bignum.Arm

theorem shapeCopy_ok (s : State) {dst src : BitVec 32} {bs : List Byte} {bits : Nat}
    (h : ShapeContext dst src bs bits s) :
    WP isa VG.Impl.Ffdh.Arm.ParameterCandidate.shapeCopy s fun t =>
      ShapeContext dst src bs bits t ∧
      (∀ i < bs.length, t.mem (State.addr (dst + BitVec.ofNat 32 i)) = bs[i]?.getD 0) ∧
      Frame [⟨State.addr dst, bs.length⟩] s.mem t.mem ∧ Rest [.r0, .r1, .r2, .lr] s t := by
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.shapeCopy
  refine WP.seq (WP.mono (shapeCopyHead_ok s h) ?_)
  rintro u ⟨⟨dest, source, count, memory⟩, rest⟩
  have context := h.after_memory memory rest
  refine WP.mono (copyBytes_ok u
    (copyCtx_of_regions u src dst (by have := h.size; omega_using [this]) h.sourceFits h.destFits
      context.read context.write h.buffers)
    (by have := h.size; omega_using [this]) source dest count) ?_
  intro t copied
  have frame := copied.frame h.destFits
  refine ⟨context.after_output frame copied.rest, ?_, ?_, (rest.mono (by simp)).trans copied.rest⟩
  · intro i hi
    rw [copied.copied i hi, memory]
    exact h.byte hi
  · rw [memory] at frame
    exact frame

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! ### `Ffdh.Arm.ParameterCandidate.ShapeLast`, which only this module used -/

section

/-! Make the copied candidate odd by setting its final octet's low bit. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Ffdh.Arm
open VG.Proof.X25519.Arm (Rest)

theorem byteOrOne (b : Byte) : ((b.setWidth 32 ||| (1 : BitVec 32)).setWidth 8) = b ||| 1 := by
  rw [BitVec.setWidth_or]
  simp

theorem shapeLast_ok (s : State) (n : Nat)
    (slotRead : InRegions (s.rd ++ s.wr) (State.addr (s.sp + 12)) 4)
    (slot : s.mem.readW (State.addr (s.sp + 12)) 32 = BitVec.ofNat 32 n)
    (read : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r4 + BitVec.ofNat 32 n - 1)) 1)
    (write : InRegions s.wr (State.addr (s.gpr .r4 + BitVec.ofNat 32 n - 1)) 1) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeLast) s fun t =>
      (t.gpr .r4 = s.gpr .r4 + BitVec.ofNat 32 n - 1 ∧
        t.mem = s.mem.writeW (State.addr (s.gpr .r4 + BitVec.ofNat 32 n - 1))
          (s.mem (State.addr (s.gpr .r4 + BitVec.ofNat 32 n - 1)) ||| 1)) ∧
        Rest [.r3, .r4, .r5] s t := by
  refine withRest_all [.r3, .r4, .r5] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.shapeLast
  ffrun [show (12#32) = (12 : BitVec 32) from rfl, BitVec.add_zero,
    slotRead, slot, read, write, byteOrOne]

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! Setting the final bit preserves the full shaped encoding and its frame. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.X25519.Arm

theorem shapeOdd_ok (s : State) {dst src : BitVec 32} {bs xs : List Byte} {bits : Nat}
    (h : ShapeContext dst src bs bits s) (length : xs.length = bs.length)
    (copied : ∀ i < bs.length, s.mem (State.addr (dst + BitVec.ofNat 32 i)) = xs[i]?.getD 0)
    (dest : s.gpr .r4 = dst) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeLast) s fun t =>
      ShapeContext dst src bs bits t ∧
      (∀ i < bs.length, t.mem (State.addr (dst + BitVec.ofNat 32 i)) =
        (VG.Proof.Ffdh.ParameterCandidate.lastOne xs).getD i 0) ∧
      Frame [⟨State.addr dst, bs.length⟩] s.mem t.mem ∧ Rest [.r3, .r4, .r5] s t := by
  have size := h.size
  have last : bs.length - 1 < bs.length := by omega_using [size]
  have ptr : s.gpr .r4 + BitVec.ofNat 32 bs.length - 1 =
      dst + BitVec.ofNat 32 (bs.length - 1) := by
    rw [dest, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    change dst + (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 1) = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [size])]
  refine WP.mono (shapeLast_ok s bs.length (h.frame.read (d := 12) (by decide))
    (h.frame.saved 12 (by decide)) (by rw [ptr]; exact h.readByte last)
    (by rw [ptr]; exact h.writeByte last)) ?_
  rintro t ⟨⟨_, mem⟩, rest⟩
  rw [ptr, copied _ last] at mem
  have frame : Frame [⟨State.addr dst, bs.length⟩] s.mem t.mem := by
    rw [mem]
    exact (Frame.refl _ _).writeW (by simp) _ (h.containsByte last)
  refine ⟨h.after_output frame rest, ?_, frame, rest⟩
  intro i hi
  have hi' : i < xs.length := by omega_using [length, hi]
  rw [VG.Proof.Ffdh.ParameterCandidate.lastOne_getD hi', length, mem, VG.WriteBytes.writeW8_apply]
  by_cases final : i + 1 = bs.length
  · have same : i = bs.length - 1 := by omega_using [final]
    subst i
    rw [ite_eq_left rfl, ite_eq_left final]
    rfl
  · have different : State.addr (dst + BitVec.ofNat 32 i) ≠
        State.addr (dst + BitVec.ofNat 32 (bs.length - 1)) := by
      intro same
      have := h.copyCtx.distinct i hi (bs.length - 1) last same
      omega_using [size, final, this]
    rw [ite_eq_right different, ite_eq_right final]
    exact copied i hi

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

/-! ### `Ffdh.Arm.ParameterCandidate.CandidateTest`, which this module and modules that import it used -/

section

/-! A complete candidate q/p test with exact shared witness-stream consumption. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.X25519.Arm
open VG.Proof.MillerRabin.Arm (RoundImpl)

def CandidateTestEnd (p : CandidateParams) (q : Bool) (used : Nat) (s t : State) : Prop :=
  ∃ next, CandidateContext p next t ∧ used ≤ next ∧
    t.gpr .r3 = BitVec.ofNat 32 (witnessResultStatus (witnessRemaining (candidatePhase p q) used 0)) ∧
    (∀ pass rest, witnessRemaining (candidatePhase p q) used 0 = some (pass, rest) → rest = p.bytes.drop next) ∧
    Spec.Rsa.bytesAt t.mem (State.addr p.out) p.length = Spec.Rsa.bytesAt s.mem (State.addr p.out) p.length ∧
    Frame (phaseCallRegions (candidatePhase p q) s.sp) s.mem t.mem ∧ Rest roundClobbers s t

theorem candidateTest_ok (b : VG.Proof.Bignum.Arm.MontBackend) (v : RoundImpl) {s : State} {p : CandidateParams} {consumed : Nat} {q : Bool}
    (h : CandidateContext p consumed s)
    (number : Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (State.addr p.out) p.length) = (candidatePhase p q).modulus)
    (odd : (candidatePhase p q).modulus % 2 = 1) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterCandidate.test q (VG.Impl.Bignum.Arm.MontCall.op b.name b.mul) v.name v.code) s (CandidateTestEnd p q consumed s) := by
  rw [VG.Impl.Ffdh.Arm.ParameterCandidate.test, WP.seq_iff]
  refine WP.mono (candidatePhaseHead_ok h q) ?_
  rintro u ⟨context, saved, changed, rest⟩
  have phaseFrame := candidate_header_frame (p := p) (q := q) h.saved.space.nowrap changed
  have bytes := h.phase_output phaseFrame
  have numberU : Spec.Rsa.os2ip (Spec.Rsa.bytesAt u.mem (State.addr p.out) p.length) =
      (candidatePhase p q).modulus := by rw [bytes]; exact number
  refine WP.mono (phaseCall_ok b v (candidatePhaseInput context saved numberU odd)) ?_
  rintro t ⟨next, passed, state, consumedT, status, suffix, changedT, restT⟩
  have bytesT := context.phase_output changedT
  have contextT := context.after_phase state changedT restT
  rw [rest.sp] at changedT
  exact ⟨next, contextT, consumedT, status, suffix, bytesT.trans bytes, phaseFrame.trans changedT, rest.trans restT⟩

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! Final return timing depends on public status and buffer addresses. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch
open VG.Proof.MillerRabin.Arm (RoundImpl)

def CandidatePhaseResult (q : Bool) (p : CandidatePoint) (s : State) : Prop :=
  (∃ next, CandidateContext p.params next s) ∧
  s.gpr .r3 = BitVec.ofNat 32 (witnessResultStatus (witnessRemaining (candidatePhase p.params q) p.used 0))

theorem candidatePhaseResult_ct (q : Bool) : RelCT isa (Two (CandidatePhaseResult q))
    VG.Impl.Ffdh.Arm.ParameterCandidate.result (fun _ _ => True) := by
  refine two_map (fun p => (⟨p.params.out, p.params.usedPtr, p.params.length⟩,
    witnessResultStatus (witnessRemaining (candidatePhase p.params q) p.used 0))) ?_ result_ct
  intro p s h
  obtain ⟨next, ctx⟩ := h.1
  exact ⟨⟨next, ctx.result_context⟩, witnessResultStatus_bound _, h.2⟩

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

/-! ### `Ffdh.Arm.ParameterCandidate.LimitedTest`, which this module and modules that import it used -/

section

/-! ### `Ffdh.Arm.ParameterCandidate.LimitedHead`, which this module and modules that import it used -/

section

/-! Limit a prepared p header while preserving all candidate metadata and tape counters. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterCandidate/LimitStore.lean`, which only this module imported.
section

/-! The native header limits the first p phase to one round or subtracts that round. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.X25519.Arm

theorem phaseLimit_ok (first : Bool) {s : State} {checks : Nat} (positive : 0 < checks)
    (stack : Workspace s s.sp 72)
    (saved : s.mem.readW (State.addr (s.sp + 52#32)) 32 = BitVec.ofNat 32 checks) :
    WP isa (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.phaseLimit first)) s fun t =>
      t.mem = s.mem.writeW (State.addr (s.sp + 52#32)) (BitVec.ofNat 32 (limitedChecks first checks)) ∧
      Rest [.r1, .r12] s t := by
  have read : InRegions (s.rd ++ s.wr) (State.addr (s.sp + 52#32)) 4 := by
    rw [VG.Arm.addr_add (by have := stack.nowrap; omega)]
    exact stack.read (by decide)
  have write : InRegions s.wr (State.addr (s.sp + 52#32)) 4 := by
    rw [VG.Arm.addr_add (by have := stack.nowrap; omega)]
    exact stack.write (by decide)
  have subtract : BitVec.ofNat 32 checks - 1 = BitVec.ofNat 32 (checks - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) positive
  refine withRest_all [.r1, .r12] ?_ (by cases first <;> rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.phaseLimit VG.Impl.Ffdh.Arm.ParameterCandidate.save limitedChecks
  cases first <;> ffrun [List.cons_append, List.nil_append, BitVec.add_zero, read, write, saved, subtract]
  all_goals rfl

end VG.Proof.Ffdh.Arm.ParameterCandidate
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm VG.Proof.X25519.Arm

theorem limitedHead_ok {s : State} {p : CandidateParams} {used : Nat}
    (h : CandidateContext p used s) (first : Bool) :
    WP isa (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.phaseHead false ++
      VG.Impl.Ffdh.Arm.ParameterCandidate.phaseLimit first)) s fun t =>
      CandidateContext p used t ∧ SavedFrame (witnessValues (limitedPhase p first) used 0) witnessSlots t ∧
      Frame [⟨State.addr (s.sp + 44#32), 16⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  rw [WP.block_append_iff]
  refine WP.mono (candidatePhaseHead_ok h false) ?_
  rintro u ⟨ctx, saved, changed, rest⟩
  have checks : 0 < Spec.Ffdh.primeChecks p.bits := by unfold Spec.Ffdh.primeChecks; split <;> decide
  refine WP.mono (phaseLimit_ok first checks ctx.saved.space (saved.saved 52 (by decide))) ?_
  rintro t ⟨memory, restT⟩
  have frame : Frame [⟨State.addr (u.sp + 44#32), 16⟩] u.mem t.mem := by
    rw [memory]
    refine (Frame.refl _ _).writeW (r := ⟨State.addr (u.sp + 44#32), 16⟩) (by simp) _ ?_
    rw [VG.Arm.addr_add (by have := ctx.saved.space.nowrap; omega_using [this]),
      VG.Arm.addr_add (by have := ctx.saved.space.nowrap; omega_using [this])]
    exact Offset.contains _ (by decide) (by decide) (by decide)
  have usedWord : t.mem.readW (State.addr (t.sp + 40#32)) 32 = BitVec.ofNat 32 used := by
    rw [restT.sp, memory, phaseStore_word _ _ ctx.saved.space.nowrap (by decide) (by decide) (by decide) _]
    exact ctx.saved.saved 40 (by decide)
  have phaseFrame := candidate_header_frame (p := p) (q := false) ctx.saved.space.nowrap frame
  refine ⟨ctx.after_frame ctx.consumedBound usedWord (candidate_phase_frame phaseFrame) restT, ?_, ?_,
    rest.trans (restT.mono (by simp [roundClobbers]))⟩
  · refine ⟨by rw [restT.sp]; exact saved.space.congr restT.wr, ?_⟩
    intro d hd
    simp only [witnessSlots, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [restT.sp, memory, phaseStore_word _ _ ctx.saved.space.nowrap (by decide) (by decide) (by decide) _]
    all_goals first | rfl | exact saved.saved _ (by decide)
  · rw [rest.sp] at frame
    exact changed.trans frame

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! One limited p batch with exact shared witness-stream consumption. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.X25519.Arm
open VG.Proof.MillerRabin.Arm (RoundImpl)

def LimitedTestEnd (p : CandidateParams) (first : Bool) (used : Nat) (s t : State) : Prop :=
  ∃ next, CandidateContext p next t ∧ used ≤ next ∧
    t.gpr .r3 = BitVec.ofNat 32 (witnessResultStatus (witnessRemaining (limitedPhase p first) used 0)) ∧
    (∀ pass rest, witnessRemaining (limitedPhase p first) used 0 = some (pass, rest) → rest = p.bytes.drop next) ∧
    Spec.Rsa.bytesAt t.mem (State.addr p.out) p.length = Spec.Rsa.bytesAt s.mem (State.addr p.out) p.length ∧
    Frame (phaseCallRegions (limitedPhase p first) s.sp) s.mem t.mem ∧ Rest roundClobbers s t

theorem limitedTest_ok (b : VG.Proof.Bignum.Arm.MontBackend) (v : RoundImpl) {s : State} {p : CandidateParams} {consumed : Nat} {first : Bool}
    (h : CandidateContext p consumed s)
    (number : Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (State.addr p.out) p.length) = (limitedPhase p first).modulus)
    (odd : (limitedPhase p first).modulus % 2 = 1) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterCandidate.testLimited first (VG.Impl.Bignum.Arm.MontCall.op b.name b.mul) v.name v.code) s (LimitedTestEnd p first consumed s) := by
  rw [VG.Impl.Ffdh.Arm.ParameterCandidate.testLimited, WP.seq_iff]
  refine WP.mono (limitedHead_ok h first) ?_
  rintro u ⟨context, saved, changed, rest⟩
  have phaseFrame := candidate_header_frame (p := p) (q := false) h.saved.space.nowrap changed
  have bytes := h.phase_output phaseFrame
  have numberU : Spec.Rsa.os2ip (Spec.Rsa.bytesAt u.mem (State.addr p.out) p.length) =
      (limitedPhase p first).modulus := by rw [bytes]; exact number
  refine WP.mono (phaseCall_ok b v (candidatePhaseInputWithChecks context saved numberU (p.limited_bounds first).1 (p.limited_bounds first).2 odd)) ?_
  rintro t ⟨next, passed, state, consumedT, status, suffix, changedT, restT⟩
  have bytesT := context.phase_output (q := false) changedT
  have contextT := context.after_frame state.usedBound (state.saved.saved 40 (by decide))
    (candidate_phase_frame (p := p) (q := false) changedT) restT
  rw [rest.sp] at changedT
  exact ⟨next, contextT, consumedT, status, suffix, bytesT.trans bytes, phaseFrame.trans changedT, rest.trans restT⟩

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! ### `Ffdh.Arm.ParameterCandidate.CandidateShape`, which the modules that import this one used -/

section

/-! Candidate shaping draws exactly the first p-width bytes of the original tape. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterCandidate/Shape.lean`, which only this module imported.
section

/-! Complete native shaping of the first candidate drawn from the tape. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.X25519.Arm
open VG.Proof.Ffdh.ParameterCandidate (topCut topCut_length lastOne_length shapedOctets shapedOctets_value)

private def shapeRegs : List Reg := [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .lr]

theorem shapeP_ok (s : State) {dst src : BitVec 32} {bs : List Byte} {bits : Nat}
    (h : ShapeContext dst src bs bits s) :
    WP isa VG.Impl.Ffdh.Arm.ParameterCandidate.shapeP s fun t =>
      ShapeContext dst src bs bits t ∧
      Spec.Rsa.bytesAt t.mem (State.addr dst) bs.length = shapedOctets bs ((bits - 1) % 8) ∧
      Spec.Rsa.os2ip (Spec.Rsa.bytesAt t.mem (State.addr dst) bs.length) =
        VG.Spec.Ffdh.candidateOf bits (Spec.Rsa.os2ip bs) ∧
      Frame [⟨State.addr dst, bs.length⟩] s.mem t.mem ∧
      Rest [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .lr] s t := by
  have size := h.size
  have nonempty : bs ≠ [] := by intro nil; simp only [nil, List.length_nil] at size; omega
  have bitBound := Nat.mod_lt (bits - 1) (by decide : 0 < 8)
  have cutLength := topCut_length nonempty ((bits - 1) % 8)
  have cutNonempty : topCut bs ((bits - 1) % 8) ≠ [] := by simp [topCut]
  have shapedLength : (shapedOctets bs ((bits - 1) % 8)).length = bs.length :=
    (lastOne_length cutNonempty).trans cutLength
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.shapeP VG.Impl.Ffdh.Arm.ParameterCandidate.seqs
  refine WP.seq (WP.mono (shapeCopy_ok s h) ?_)
  rintro u ⟨contextU, copied, frameU, restU⟩
  refine WP.seq (WP.mono (shapeMasks_ok u (by have := h.minBits; omega) (by have := h.maxBits; omega)
    (contextU.frame.read (d := 24) (by decide)) (contextU.frame.saved 24 (by decide))) ?_)
  rintro v ⟨mask, memory, restV⟩
  have contextV := contextU.after_memory memory restV
  have bytesV : ∀ i < bs.length, v.mem (State.addr (dst + BitVec.ofNat 32 i)) = bs[i]?.getD 0 := by
    intro i hi
    rw [memory]
    exact copied i hi
  refine WP.seq (WP.mono (shapeTop_ok v contextV bitBound bytesV mask) ?_)
  rintro w ⟨contextW, destW, bytesW, frameW, restW⟩
  refine WP.seq (WP.mono (shapeOdd_ok w contextW cutLength (by
    intro i hi
    simpa only [List.getD_eq_getElem?_getD] using bytesW i hi) destW) ?_)
  rintro t ⟨contextT, bytesT, frameT, restT⟩
  have encoding : Spec.Rsa.bytesAt t.mem (State.addr dst) bs.length = shapedOctets bs ((bits - 1) % 8) := by
    apply List.ext_getElem
    · rw [VG.Proof.Bignum.bytesAt_length]
      exact shapedLength.symm
    · intro i hi hi'
      have bound : i < bs.length := by rwa [VG.Proof.Bignum.bytesAt_length] at hi
      have byte := bytesT i bound
      rw [VG.Arm.addr_add (by have := h.destFits; omega)] at byte
      simp only [Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range]
      change t.mem (State.addr dst + BitVec.ofNat 64 i) =
        (shapedOctets bs ((bits - 1) % 8)).getD i 0 at byte
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', Option.getD_some] using byte
  have frameV : Frame [⟨State.addr dst, bs.length⟩] s.mem v.mem := by
    rw [memory]
    exact frameU
  have restUV : Rest shapeRegs s v := (restU.mono (by simp [shapeRegs])).trans (restV.mono (by simp [shapeRegs]))
  have restUW : Rest shapeRegs s w := restUV.trans (restW.mono (by simp [shapeRegs]))
  refine WP.block_nil ⟨contextT, encoding, ?_, (frameV.trans frameW).trans frameT,
    restUW.trans (restT.mono (by simp [shapeRegs]))⟩
  rw [encoding, shapedOctets_value (bits := bits) (j := (bits - 1) % 8) nonempty bitBound (by have := h.length; have := h.minBits; omega)]

end VG.Proof.Ffdh.Arm.ParameterCandidate
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Ffdh.ParameterCandidate (shapedOctets)

theorem CandidateContext.shape_context {s : State} {p : CandidateParams} {consumed : Nat}
    (h : CandidateContext p consumed s) (enough : p.length ≤ p.bytes.length) :
    ShapeContext p.out p.tape (p.bytes.take p.length) p.bits s := by
  have size : (p.bytes.take p.length).length = p.length := by rw [List.length_take, Nat.min_eq_left enough]
  refine ⟨h.saved.project ?_ ?_, by have := p.minBits; omega_using [this], p.maxBits, size, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp only [shapeSlots, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [candidateSlots]
  · intro d hd
    rw [size]
    simp only [shapeSlots, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rfl
  · rw [size]
    have := p.tapeFits
    omega_using [enough, this]
  · rw [size]
    exact p.outputFits
  · rw [size]
    simpa only [BitVec.add_zero] using CallLay.inRegions_sub h.tapeRead
      (off := 0) (by omega_using [enough] : 0 + p.length ≤ p.bytes.length) (by have := p.tapeCount; omega_using [this])
  · rw [size]
    exact h.outputWrite
  · rw [size]
    exact p.outputTape.symm.sub_left (Region.sub_prefix enough)
  · rw [size]
    exact h.stackOutput.symm
  · rw [size]
    have slice := VG.Proof.Dsa.bytesAt_slice s.mem (State.addr p.tape)
      (offset := 0) (len := p.length) (by omega_using [enough] : 0 + p.length ≤ p.bytes.length)
    simpa only [List.drop_zero, BitVec.add_zero, h.tapeBytes] using slice.symm

theorem candidateShape_ok {s : State} {p : CandidateParams} {consumed : Nat}
    (h : CandidateContext p consumed s) (enough : p.length ≤ p.bytes.length) :
    WP isa VG.Impl.Ffdh.Arm.ParameterCandidate.shapeP s fun t =>
      CandidateContext p consumed t ∧
      Spec.Rsa.bytesAt t.mem (State.addr p.out) p.length =
        shapedOctets (p.bytes.take p.length) ((p.bits - 1) % 8) ∧
      Spec.Rsa.os2ip (Spec.Rsa.bytesAt t.mem (State.addr p.out) p.length) = p.candidate ∧
      Frame [⟨State.addr p.out, p.length⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  refine WP.mono (shapeP_ok s (h.shape_context enough)) ?_
  rintro t ⟨_, bytes, value, changed, rest⟩
  have size : (p.bytes.take p.length).length = p.length := by rw [List.length_take, Nat.min_eq_left enough]
  rw [size] at bytes value changed
  exact ⟨h.after_output changed rest, bytes, value, changed, rest.mono (by simp [roundClobbers])⟩

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! ### `Ffdh.Arm.ParameterCandidate.CTLimitedTest`, which this module and modules that import it used -/

section

/-! The first or remaining p witness batch has a public trace. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch
open VG.Proof.MillerRabin.Arm (RoundImpl)

private def limitedPhasePoint (first : Bool) (p : CandidatePoint) : PhasePoint :=
  ⟨limitedPhase p.params first, p.params.out, p.params.length, p.used⟩

private theorem limitedPhaseStart_ok (first : Bool) (p : CandidatePoint) (s : State) (h : CandidateTestStart false p s) :
    WP isa (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.phaseHead false ++
      VG.Impl.Ffdh.Arm.ParameterCandidate.phaseLimit first)) s (PhaseStart (limitedPhasePoint first p)) := by
  refine WP.mono (limitedHead_ok h.1 first) ?_
  rintro t ⟨context, saved, changed, _⟩
  have phaseFrame := candidate_header_frame (p := p.params) (q := false) h.1.saved.space.nowrap changed
  have bytes := h.1.phase_output phaseFrame
  exact candidatePhaseInputWithChecks context saved (by rw [bytes]; exact h.2.1)
    (p.params.limited_bounds first).1 (p.params.limited_bounds first).2 h.2.2

theorem limitedTest_ct (b : VG.Proof.Bignum.Arm.MontBackend) (v : RoundImpl) (first : Bool) : RelCT isa (Two (CandidateTestStart false))
    (VG.Impl.Ffdh.Arm.ParameterCandidate.testLimited first (VG.Impl.Bignum.Arm.MontCall.op b.name b.mul) v.name v.code) (fun _ _ => True) := by
  have limitTrace : RelCT isa (fun s t => s.sp = t.sp)
      (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.phaseLimit first)) (fun s t => s.sp = t.sp) := by
    cases first <;> exact RelCT.block_append
      ((VG.Proof.Bignum.Arm.stackOnly_ct _ rfl).seq (save_ct .r1 52))
  have headerTrace := RelCT.block_append ((phaseHead_ct false).seq limitTrace)
  have head := two_post (headerTrace.mono (fun _ _ ⟨_, _, _, sp⟩ => sp) (fun _ _ _ => trivial))
    (limitedPhaseStart_ok first)
  exact head.seq ((phaseCall_ct b v).mono
    (fun _ _ ⟨p, left, right, sp⟩ => ⟨limitedPhasePoint first p, left, right, sp⟩) (fun _ _ h => h))

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! Return a public witness-engine answer regardless of which batch produced it. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch
open VG.Proof.MillerRabin.Arm (RoundImpl)

def CandidateAnswerResult (answer : CandidatePoint → Option (Bool × List Byte)) (p : CandidatePoint) (s : State) : Prop :=
  (∃ next, CandidateContext p.params next s) ∧ s.gpr .r3 = BitVec.ofNat 32 (witnessResultStatus (answer p))

def limitedAnswer (first : Bool) (p : CandidatePoint) : Option (Bool × List Byte) :=
  witnessRemaining (limitedPhase p.params first) p.used 0

theorem limitedTestResult_ct (b : VG.Proof.Bignum.Arm.MontBackend) (v : RoundImpl) (first : Bool) : RelCT isa (Two (CandidateTestStart false))
    (VG.Impl.Ffdh.Arm.ParameterCandidate.testLimited first (VG.Impl.Bignum.Arm.MontCall.op b.name b.mul) v.name v.code) (Two (CandidateAnswerResult (limitedAnswer first))) :=
  two_post (limitedTest_ct b v first) (fun _ _ h => WP.mono (limitedTest_ok b v h.1 h.2.1 h.2.2)
    (fun _ ⟨next, ctx, _, status, _, _, _, _⟩ => ⟨⟨next, ctx⟩, status⟩))

theorem candidateAnswerResult_ct (answer : CandidatePoint → Option (Bool × List Byte)) :
    RelCT isa (Two (CandidateAnswerResult answer)) VG.Impl.Ffdh.Arm.ParameterCandidate.result (fun _ _ => True) := by
  refine two_map (fun p => (⟨p.params.out, p.params.usedPtr, p.params.length⟩, witnessResultStatus (answer p))) ?_ result_ct
  intro p s h
  obtain ⟨next, ctx⟩ := h.1
  exact ⟨⟨next, ctx.result_context⟩, witnessResultStatus_bound _, h.2⟩

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

/-! ### `Ffdh.Arm.ParameterCandidate.CTShapeCopy`, which only this module used -/

section

/-! The initial candidate copy uses only public buffer pointers and byte count. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_post two_taint)

structure ShapeData where
  dst : BitVec 32
  src : BitVec 32
  bytes : List Byte
  bits : Nat

def ShapeStart (p : ShapeData) (s : State) : Prop := ShapeContext p.dst p.src p.bytes p.bits s

def CopyPointers (p : ShapeData) (s : State) : Prop :=
  s.gpr .r0 = p.dst ∧ s.gpr .r1 = p.src ∧ s.gpr .lr = BitVec.ofNat 32 p.bytes.length

theorem shapeCopy_ct : RelCT isa (Two ShapeStart) VG.Impl.Ffdh.Arm.ParameterCandidate.shapeCopy (fun _ _ => True) := by
  have headTrace : RelCT isa (Two ShapeStart) (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeCopyHead)
      (fun _ _ => True) :=
    (stackLoads_ct [(.r0, 4), (.r1, 16), (.lr, 12)]).mono
      (fun _ _ ⟨_, _, _, sp⟩ => sp) (fun _ _ _ => trivial)
  have head := two_post headTrace (Ψ := CopyPointers) (fun p s h =>
    WP.mono (shapeCopyHead_ok s h) (fun _ ⟨⟨dst, src, count, _⟩, _⟩ => ⟨dst, src, count⟩))
  obtain ⟨hint, checked⟩ := copyLoop_taint
  have body : RelCT isa (Two CopyPointers) VG.Impl.Bignum.Arm.copyBytes (fun _ _ => True) := by
    refine two_taint [.r0, .r1, .lr] ?_ checked
    intro p s t a b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact a.1.trans b.1.symm
    · exact a.2.1.trans b.2.1.symm
    · exact a.2.2.trans b.2.2.symm
  exact head.seq body

end VG.Proof.Ffdh.Arm.ParameterCandidate

end

end

/-! Complete candidate shaping leaks only the public source, destination and bit width. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterCandidate/CTShapeMask.lean`, which only this module imported.
section

/-! Candidate mask construction uses the public bit count, including partial octets. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.X25519.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_post two_taint)

private def MaskLoaded (p : ShapeData) (s : State) : Prop := s.gpr .r6 = BitVec.ofNat 32 p.bits
private def MaskCount (p : ShapeData) (s : State) : Prop := s.gpr .r6 = BitVec.ofNat 32 ((p.bits - 1) % 8 + 1)

private theorem maskHead_ct : RelCT isa (Two ShapeStart)
    (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMaskHead) (fun _ _ => True) := by
  have load : RelCT isa (Two ShapeStart) (.block [.ldrSp .r6 24]) (Two MaskLoaded) :=
    two_post ((loadStack_ct .r6 24).mono (fun _ _ ⟨_, _, _, sp⟩ => sp) (fun _ _ _ => trivial)) (fun p s h => by
      refine wp_loadStack (a := State.addr (s.sp + 24#32)) (by decide) rfl (h.frame.read (by decide)) fun t loaded => WP.block_nil ?_
      exact loaded.gpr.trans (h.frame.saved 24 (by decide)))
  obtain ⟨hint, checked⟩ := maskHeadTail_taint
  have tail : RelCT isa (Two MaskLoaded) (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMaskHead.drop 1))
      (fun _ _ => True) := by
    refine two_taint [.r6] ?_ checked
    intro p s t a b r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact a.trans b.symm
  exact RelCT.block_append (load.seq tail)

theorem shapeMasks_ct : RelCT isa (Two ShapeStart)
    VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMasks (fun _ _ => True) := by
  have head : RelCT isa (Two ShapeStart) (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMaskHead) (Two MaskCount) :=
    two_post maskHead_ct (fun p s h => WP.mono (shapeMaskHead_ok s
      (by have := h.minBits; omega) (by have := h.maxBits; omega)
      (h.frame.read (by decide)) (h.frame.saved 24 (by decide))) (fun _ ⟨⟨count, _, _⟩, _⟩ => count))
  obtain ⟨hint, checked⟩ := maskLoop_taint
  have body : RelCT isa (Two MaskCount) (.loop (.block VG.Impl.Ffdh.Arm.ParameterCandidate.maskStep) .ne)
      (fun _ _ => True) := by
    refine two_taint [.r6] ?_ checked
    intro p s t a b r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact a.trans b.symm
  exact head.seq body

end VG.Proof.Ffdh.Arm.ParameterCandidate
end

end

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterCandidate/CTShapeEnds.lean`, which only this module imported.
section

/-! The first/last-octet stores have public addresses, independent of their byte values. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.X25519.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_post two_taint)

private def FirstPointer (p : ShapeData) (s : State) : Prop := s.gpr .r4 = p.dst

def ShapeDest (p : ShapeData) (s : State) : Prop := ShapeStart p s ∧ s.gpr .r4 = p.dst

private def LastPointers (p : ShapeData) (s : State) : Prop :=
  s.gpr .r4 = p.dst ∧ s.gpr .r5 = BitVec.ofNat 32 p.bytes.length

theorem shapeFirst_ct : RelCT isa (Two ShapeStart)
    (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeFirst) (fun _ _ => True) := by
  have load : RelCT isa (Two ShapeStart) (.block [.ldrSp .r4 4]) (Two FirstPointer) :=
    two_post ((loadStack_ct .r4 4).mono (fun _ _ ⟨_, _, _, sp⟩ => sp) (fun _ _ _ => trivial)) (fun p s h => by
      refine wp_loadStack (a := State.addr (s.sp + 4#32)) (by decide) rfl (h.frame.read (by decide)) fun t loaded => WP.block_nil ?_
      exact loaded.gpr.trans (h.frame.saved 4 (by decide)))
  obtain ⟨hint, checked⟩ := shapeFirstTail_taint
  have tail : RelCT isa (Two FirstPointer) (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.shapeFirst.drop 1))
      (fun _ _ => True) := by
    refine two_taint [.r4] ?_ checked
    intro p s t a b r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact a.trans b.symm
  exact RelCT.block_append (load.seq tail)

theorem shapeLast_ct : RelCT isa (Two ShapeDest)
    (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeLast) (fun _ _ => True) := by
  have load : RelCT isa (Two ShapeDest) (.block [.ldrSp .r5 12]) (Two LastPointers) :=
    two_post ((loadStack_ct .r5 12).mono (fun _ _ ⟨_, _, _, sp⟩ => sp) (fun _ _ _ => trivial)) (fun p s h => by
      refine wp_loadStack (a := State.addr (s.sp + 12#32)) (by decide) rfl (h.1.frame.read (by decide)) fun t loaded => WP.block_nil ?_
      exact ⟨(loaded.other .r4 (by decide)).trans h.2, loaded.gpr.trans (h.1.frame.saved 12 (by decide))⟩)
  obtain ⟨hint, checked⟩ := shapeLastTail_taint
  have tail : RelCT isa (Two LastPointers) (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.shapeLast.drop 1))
      (fun _ _ => True) := by
    refine two_taint [.r4, .r5] ?_ checked
    intro p s t a b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact a.1.trans b.1.symm
    · exact a.2.trans b.2.symm
  exact RelCT.block_append (load.seq tail)

end VG.Proof.Ffdh.Arm.ParameterCandidate
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_post two_mono)

private def ShapeCopied (p : ShapeData) (s : State) : Prop := ShapeStart p s ∧
  ∀ i < p.bytes.length, s.mem (State.addr (p.dst + BitVec.ofNat 32 i)) = p.bytes[i]?.getD 0

private def ShapeMasked (p : ShapeData) (s : State) : Prop := ShapeCopied p s ∧
  s.gpr .r7 = BitVec.ofNat 32 (2 ^ ((p.bits - 1) % 8 + 1) - 1)

private def ShapeTopped (p : ShapeData) (s : State) : Prop := ShapeDest p s ∧
  ∀ i < p.bytes.length, s.mem (State.addr (p.dst + BitVec.ofNat 32 i)) =
    (VG.Proof.Ffdh.ParameterCandidate.topCut p.bytes ((p.bits - 1) % 8)).getD i 0

theorem shapeP_ct : RelCT isa (Two ShapeStart) VG.Impl.Ffdh.Arm.ParameterCandidate.shapeP (fun _ _ => True) := by
  have copy : RelCT isa (Two ShapeStart) VG.Impl.Ffdh.Arm.ParameterCandidate.shapeCopy (Two ShapeCopied) :=
    two_post shapeCopy_ct (fun _ s h => WP.mono (shapeCopy_ok s h)
      (fun _ ⟨context, bytes, _, _⟩ => ⟨context, bytes⟩))
  have mask : RelCT isa (Two ShapeCopied) VG.Impl.Ffdh.Arm.ParameterCandidate.shapeMasks (Two ShapeMasked) :=
    two_post (shapeMasks_ct.mono (fun _ _ h => two_mono (fun _ _ h => h.1) h) (fun _ _ h => h)) (fun p s h => by
      refine WP.mono (shapeMasks_ok s (by have := h.1.minBits; omega_using [this]) (by have := h.1.maxBits; omega_using [this])
        (h.1.frame.read (by decide)) (h.1.frame.saved 24 (by decide))) ?_
      rintro t ⟨mask, memory, rest⟩
      exact ⟨⟨h.1.after_memory memory rest, by rw [memory]; exact h.2⟩, mask⟩)
  have top : RelCT isa (Two ShapeMasked) (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeFirst) (Two ShapeTopped) :=
    two_post (shapeFirst_ct.mono (fun _ _ h => two_mono (fun _ _ h => h.1.1) h) (fun _ _ h => h)) (fun p s h => by
      refine WP.mono (shapeTop_ok s h.1.1 (Nat.mod_lt _ (by decide : 0 < 8)) h.1.2 h.2) ?_
      rintro t ⟨context, ptr, bytes, _, _⟩
      exact ⟨⟨context, ptr⟩, bytes⟩)
  have last : RelCT isa (Two ShapeTopped) (.block VG.Impl.Ffdh.Arm.ParameterCandidate.shapeLast) (fun _ _ => True) :=
    shapeLast_ct.mono (fun _ _ h => two_mono (fun _ _ h => h.1) h) (fun _ _ h => h)
  exact copy.seq (mask.seq (top.seq (last.seq (RelCT.block_nil (fun _ _ h => h)))))

end VG.Proof.Ffdh.Arm.ParameterCandidate
