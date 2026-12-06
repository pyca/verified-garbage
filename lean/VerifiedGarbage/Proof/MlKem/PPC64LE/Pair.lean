module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Pair
public import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
public import VerifiedGarbage.Proof.MlKem.PPC64LE.HashTop
public import VerifiedGarbage.Proof.Sha3.Seed34
public import VerifiedGarbage.Proof.Sha3.X2Contract
public import VerifiedGarbage.Proof.Sha3.PPC64LE.X2
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
import VerifiedGarbage.Proof.MlKem.KPke

/-!
# ML-KEM on PPC64LE: `vg_mlkem_sample_ntt_x2`, correctness

The phases of the function (`Impl/MlKem/PPC64LE/Pair.lean`), each proved
from the state the previous one leaves: our caller's registers saved
(`save_env`), what every later phase keeps (`Env`); the lanes' first values
into registers (`setup_ok`); the seeds and the states stored, lane by lane
(`stores_ok`, for both), the seeds as `ρ ‖ idx` (`seed_bytes`) and the
states as the padded seeds (`st0_eq`); three permutations of both states by
`vg_keccak_f1600_x2`, each followed by a block of each stream's output
(`xof_ok`, with the invariant `XInv`: the output so far is the XOF's,
`xofByte`); then `vg_mlkem_sample_ntt_from` on each stream
(`Sample.correctFrom`), and our caller's registers restored.
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Pair

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE VG.Impl.MlKem.PPC64LE.Pair
open VG.Spec.MlKem
open VG.Proof.MlKem.PPC64LE.Sample (gpr_write_pres readW_writeW_off gpr_ce)
open VG.Impl.Sha3.PPC64LE.Stream (mov)

section
variable (s₀ : State)

abbrev RHO : Addr := s₀.gpr .r3
abbrev O0 : Addr := s₀.gpr .r4
abbrev O1 : Addr := s₀.gpr .r5
abbrev S : Addr := s₀.gpr .r6
/-- The stack the callees use. -/
abbrev STK : Region := below s₀.sp 48

/-- The index of stream `k`. -/
def idx (k : Nat) : BitVec 64 := if k = 0 then s₀.gpr .r7 else s₀.gpr .r8

/-- The seed of stream `k`: `ρ ‖ idx`, the index in two bytes, little-endian. -/
def B (k : Nat) : List Byte :=
  Spec.Sha3.bytesAt s₀.mem (RHO s₀) 32 ++ [(idx s₀ k).setWidth 8, (idx s₀ k >>> 8).setWidth 8]

/-- Lane `l` of state `k` before the first permutation. -/
def laneW (k l : Nat) : BitVec 64 :=
  if l < 4 then s₀.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * l)) 64
  else if l = 4 then idx s₀ k ||| (0x1f : BitVec 16).setWidth 64 <<< 16
  else if l = 20 then BitVec.ofNat 64 1 <<< 63 else BitVec.ofNat 64 0

end

structure Pre (s₀ : State) : Prop where
  sp48 : 48 ≤ s₀.sp.toNat
  rd : s₀.rd = [⟨RHO s₀, 32⟩]
  wr : s₀.wr = [polyRegion (O0 s₀), polyRegion (O1 s₀), ⟨S s₀, size⟩]
  rho_o0 : (⟨RHO s₀, 32⟩ : Region).Disjoint (polyRegion (O0 s₀))
  rho_o1 : (⟨RHO s₀, 32⟩ : Region).Disjoint (polyRegion (O1 s₀))
  rho_s : (⟨RHO s₀, 32⟩ : Region).Disjoint ⟨S s₀, size⟩
  o0_o1 : (polyRegion (O0 s₀)).Disjoint (polyRegion (O1 s₀))
  o0_s : (polyRegion (O0 s₀)).Disjoint ⟨S s₀, size⟩
  o1_s : (polyRegion (O1 s₀)).Disjoint ⟨S s₀, size⟩
  b_rho : (STK s₀).Disjoint ⟨RHO s₀, 32⟩
  b_o0 : (STK s₀).Disjoint (polyRegion (O0 s₀))
  b_o1 : (STK s₀).Disjoint (polyRegion (O1 s₀))
  b_s : (STK s₀).Disjoint ⟨S s₀, size⟩
  frho : (RHO s₀).toNat + 32 ≤ 2 ^ 64
  fo0 : (O0 s₀).toNat + 1024 ≤ 2 ^ 64
  fo1 : (O1 s₀).toNat + 1024 ≤ 2 ^ 64
  fs : (S s₀).toNat + size ≤ 2 ^ 64
  i0 : (s₀.gpr .r7).toNat < 65536
  i1 : (s₀.gpr .r8).toNat < 65536

/-- What every phase after the first keeps: the pointers in `r27`, `r28`
and `r31`, our caller's registers and our return address in `scratch`. -/
structure Env (s₀ : State) (s : State) : Prop where
  r27 : s.gpr .r27 = O0 s₀
  r28 : s.gpr .r28 = O1 s₀
  r31 : s.gpr .r31 = S s₀
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  cs : ∀ r ∈ preserved, r ≠ .r27 → r ≠ .r28 → r ≠ .r29 → r ≠ .r30 → r ≠ .r31 → s.gpr r = s₀.gpr r
  s27 : s.mem.readW (S s₀ + BitVec.ofNat 64 4704) 64 = s₀.gpr .r27
  s28 : s.mem.readW (S s₀ + BitVec.ofNat 64 4712) 64 = s₀.gpr .r28
  s29 : s.mem.readW (S s₀ + BitVec.ofNat 64 4720) 64 = s₀.gpr .r29
  s30 : s.mem.readW (S s₀ + BitVec.ofNat 64 4728) 64 = s₀.gpr .r30
  s31 : s.mem.readW (S s₀ + BitVec.ofNat 64 4736) 64 = s₀.gpr .r31
  slr : s.mem.readW (S s₀ + BitVec.ofNat 64 4744) 64 = s₀.lr

/-! ## Addresses -/

/-- A part of `scratch`. -/
theorem s_sub {s₀ : State} {o n : Nat} (h : o + n ≤ size) :
    Region.Sub ⟨S s₀ + BitVec.ofNat 64 o, n⟩ ⟨S s₀, size⟩ :=
  Offset.sub_base _ h

section
variable {s₀ : State} (hp : Pre s₀)
include hp

/-- Two parts of `scratch`, apart. -/
theorem s_disj {o₁ n₁ o₂ n₂ : Nat} (h : o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁)
    (h₁ : o₁ + n₁ ≤ size) (h₂ : o₂ + n₂ ≤ size) :
    Region.Disjoint ⟨S s₀ + BitVec.ofNat 64 o₁, n₁⟩ ⟨S s₀ + BitVec.ofNat 64 o₂, n₂⟩ := by
  have := hp.fs
  have e : size = 4752 := rfl
  exact Offset.disjoint _ h (by omega_using [h₁, e]) (by omega_using [h₂, e])

/-- A part of `scratch` is writable. -/
theorem s_in {o n : Nat} (h : o + n ≤ size) : InRegions s₀.wr (S s₀ + BitVec.ofNat 64 o) n :=
  ⟨⟨S s₀, size⟩, by rw [hp.wr]; simp, Offset.contains_base _ h (by have := hp.fs; have e : size = 4752 := rfl; omega_using [h, e])⟩

/-- A word of `ρ` is readable. -/
theorem rho_in {i : Nat} (h : i < 4) : InRegions (s₀.rd ++ s₀.wr) (RHO s₀ + BitVec.ofNat 64 (8 * i)) 8 :=
  ⟨⟨RHO s₀, 32⟩, by rw [hp.rd]; simp, Offset.contains_base _ (by omega_using [h]) (by have := hp.frho; omega_using [h])⟩

end

/-- A region a phase writes: a part of `scratch` below the saved registers,
or an output. -/
def Wr (s₀ : State) (r : Region) : Prop :=
  (∃ o n, o + n ≤ 4704 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩) ∨ r = polyRegion (O0 s₀) ∨ r = polyRegion (O1 s₀)

theorem Wr.save {s₀ : State} (hp : Pre s₀) {r : Region} (h : Wr s₀ r ∨ r = STK s₀) :
    (⟨S s₀ + BitVec.ofNat 64 4704, 48⟩ : Region).Disjoint r := by
  have e : size = 4752 := rfl
  rcases h with (⟨o, n, ho, rfl⟩ | rfl | rfl) | rfl
  · exact s_disj hp (by omega_using [ho]) (by decide) (by omega_using [ho, e])
  · exact (hp.o0_s.sub_right (s_sub (by decide))).symm
  · exact (hp.o1_s.sub_right (s_sub (by decide))).symm
  · exact (hp.b_s.sub_right (s_sub (by decide))).symm

/-- `Env` through writes of what the phases write, and of the stack. -/
theorem Env.frame {s₀ s s' : State} (hp : Pre s₀) (h : Env s₀ s) {rs : List Region}
    (hf : Frame rs s.mem s'.mem) (hrs : ∀ r ∈ rs, Wr s₀ r ∨ r = STK s₀)
    (gp : ∀ r ∈ preserved, s'.gpr r = s.gpr r) (rd : s'.rd = s.rd) (wr : s'.wr = s.wr) (sp : s'.sp = s.sp) :
    Env s₀ s' := by
  have fs := hp.fs
  have hsv : ∀ r ∈ rs, (⟨S s₀ + BitVec.ofNat 64 4704, 48⟩ : Region).Disjoint r := fun r hr => Wr.save hp (hrs r hr)
  have k : ∀ d, 4704 ≤ d → d + 8 ≤ 4752 →
      s'.mem.readW (S s₀ + BitVec.ofNat 64 d) 64 = s.mem.readW (S s₀ + BitVec.ofNat 64 d) 64 :=
    fun d h₁ h₂ => hf.readW (Offset.contains _ h₁ (by omega_using [h₂]) (by omega_using [])) hsv (by decide)
  exact ⟨(gp _ (by decide)).trans h.r27, (gp _ (by decide)).trans h.r28, (gp _ (by decide)).trans h.r31,
    rd.trans h.rd, wr.trans h.wr, sp.trans h.sp, fun r hr a b c d e => (gp r hr).trans (h.cs r hr a b c d e),
    (k 4704 (by omega_using []) (by omega_using [])).trans h.s27, (k 4712 (by omega_using []) (by omega_using [])).trans h.s28,
    (k 4720 (by omega_using []) (by omega_using [])).trans h.s29, (k 4728 (by omega_using []) (by omega_using [])).trans h.s30,
    (k 4736 (by omega_using []) (by omega_using [])).trans h.s31, (k 4744 (by omega_using []) (by omega_using [])).trans h.slr⟩

/-- `Env` through a block that writes only registers other than ours. -/
theorem Env.regs {s₀ s t : State} (hp : Pre s₀) (h : Env s₀ s) (hm : t.mem = s.mem)
    (gp : ∀ r ∈ preserved, t.gpr r = s.gpr r) (rd : t.rd = s.rd) (wr : t.wr = s.wr) (sp : t.sp = s.sp) : Env s₀ t :=
  h.frame hp (rs := []) (by rw [hm]; exact Frame.refl _ _) (fun _ hr => absurd hr List.not_mem_nil) gp rd wr sp

/-! ## Saving our caller's registers -/

theorem save_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block save) s₀ fun s =>
        (∀ r ∈ preserved, r ≠ .r27 → r ≠ .r28 → r ≠ .r31 → s.gpr r = s₀.gpr r) ∧
        s.gpr .r27 = O0 s₀ ∧ s.gpr .r28 = O1 s₀ ∧ s.gpr .r31 = S s₀ ∧ s.gpr .r3 = RHO s₀ ∧
        s.gpr .r7 = s₀.gpr .r7 ∧ s.gpr .r8 = s₀.gpr .r8 ∧
        s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧
        s.mem = (((((s₀.mem.writeW (S s₀ + BitVec.ofNat 64 4704) (s₀.gpr .r27)).writeW
          (S s₀ + BitVec.ofNat 64 4712) (s₀.gpr .r28)).writeW (S s₀ + BitVec.ofNat 64 4720) (s₀.gpr .r29)).writeW
          (S s₀ + BitVec.ofNat 64 4728) (s₀.gpr .r30)).writeW (S s₀ + BitVec.ofNat 64 4736) (s₀.gpr .r31)).writeW
          (S s₀ + BitVec.ofNat 64 4744) s₀.lr := by
  have w1 := s_in hp (o := 4704) (n := 8) (by decide)
  have w2 := s_in hp (o := 4712) (n := 8) (by decide)
  have w3 := s_in hp (o := 4720) (n := 8) (by decide)
  have w4 := s_in hp (o := 4728) (n := 8) (by decide)
  have w5 := s_in hp (o := 4736) (n := 8) (by decide)
  have w6 := s_in hp (o := 4744) (n := 8) (by decide)
  prun [save, saved, Pair.oSave, List.map_cons, List.map_nil, List.cons_append, List.nil_append, w1, w2, w3, w4, w5, w6]
  refine ⟨fun r hr a b c => ?_, by repeat' constructor⟩
  have h0 : r ≠ .r0 := by rintro rfl; simp [preserved] at hr
  simp only [RegUpd.gpr_write, a, b, c, h0, ite_false]

/-- The registers saved: `Env` holds, and memory changed only where they are. -/
theorem save_env {s₀ : State} (hp : Pre s₀) : WP isa (.block save) s₀ fun s =>
    Env s₀ s ∧ Frame [⟨S s₀ + BitVec.ofNat 64 4704, 48⟩] s₀.mem s.mem ∧ s.gpr .r3 = RHO s₀ ∧
      s.gpr .r7 = s₀.gpr .r7 ∧ s.gpr .r8 = s₀.gpr .r8 := by
  have fs := hp.fs
  refine WP.mono (save_ok hp) fun s ⟨gcs, g27, g28, g31, g3, g7, g8, rd, wr, sp, m⟩ => ?_
  have fr : Frame [⟨S s₀ + BitVec.ofNat 64 4704, 48⟩] s₀.mem s.mem := by
    rw [m]
    refine (((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
      (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_
      |>.writeW (List.mem_singleton_self _) _ ?_ <;>
      exact Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [])
  refine ⟨⟨g27, g28, g31, rd, wr, sp, fun r hr a b _ _ c => gcs r hr a b c, ?_, ?_, ?_, ?_, ?_, ?_⟩, fr, g3, g7, g8⟩ <;>
  · rw [m]
    simp (disch := decide) only [readW_writeW_off, Mem.readW_writeW_self64]

/-! ## The lanes' first values -/

theorem i8 {i : Nat} (hi : i < 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  omega_using [hi]

/-- The index's two bytes, in the first two of lane 4. -/
theorem lane4_lo (x : BitVec 64) : (x ||| (0x1f : BitVec 16).setWidth 64 <<< 16).extractLsb' 0 8 = x.setWidth 8 ∧
    (x ||| (0x1f : BitVec 16).setWidth 64 <<< 16).extractLsb' 8 8 = (x >>> 8).setWidth 8 := by
  constructor <;> ext i hi <;> rcases i8 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

/-- The suffix, and zeros, in the rest of lane 4. -/
theorem lane4_hi (x : BitVec 64) (hx : x.toNat < 65536) {j : Nat} (hj : 2 ≤ j) (hj8 : j < 8) :
    (x ||| (0x1f : BitVec 16).setWidth 64 <<< 16).extractLsb' (8 * j) 8 = if j = 2 then 0x1f else 0 := by
  have hb : ∀ t, 16 ≤ t → x.getLsbD t = false := fun t ht =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide) ht))
  have hb' : ∀ t (h : t < 64), 16 ≤ t → x[t] = false := fun t h ht => by
    rw [← BitVec.getLsbD_eq_getElem]; exact hb t ht
  rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega_using [hj, hj8]) with rfl|rfl|rfl|rfl|rfl|rfl <;>
  · ext i hi
    rcases i8 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hb']

/-- The padding's last bit. -/
theorem pad_byte (j : Nat) (hj : j < 8) :
    (BitVec.ofNat 64 1 <<< 63).extractLsb' (8 * j) 8 = if j = 7 then 0x80 else 0 := by
  rcases i8 hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Byte `j` of a doubleword. -/
theorem byte_of_readW (m : Mem) (q : Addr) {j : Nat} (hj : j < 8) :
    m (q + BitVec.ofNat 64 j) = (m.readW q 64).extractLsb' (8 * j) 8 := by
  rw [← Mem.extractLsb'_read m q (n := 8) hj]
  simp only [Mem.readW]
  rfl

/-- The bytes of the doublewords at `q`. -/
theorem bytes_of_words {m : Mem} {q : Addr} {W : Nat → BitVec 64} {n : Nat}
    (h : ∀ l < n, m.readW (q + BitVec.ofNat 64 (8 * l)) 64 = W l) {j : Nat} (hj : j < 8 * n) :
    m (q + BitVec.ofNat 64 j) = (W (j / 8)).extractLsb' (8 * (j % 8)) 8 := by
  rw [← h (j / 8) (by omega_using [hj]), ← byte_of_readW _ _ (Nat.mod_lt _ (by decide)), BitVec.add_assoc,
    ← BitVec.ofNat_add, show 8 * (j / 8) + j % 8 = j by omega_using []]

theorem B_length (s₀ : State) (k : Nat) : (B s₀ k).length = 34 := by
  simp [B, VG.Proof.MlKem.bytesAt_length]

theorem B_get (s₀ : State) (k : Nat) {j : Nat} (hj : j < 34) :
    (B s₀ k).getD j 0 = if j < 32 then s₀.mem (RHO s₀ + BitVec.ofNat 64 j)
      else if j = 32 then (idx s₀ k).setWidth 8 else (idx s₀ k >>> 8).setWidth 8 := by
  unfold B
  by_cases h32 : j < 32
  · rw [ite_eq_left h32, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by rw [VG.Proof.MlKem.bytesAt_length]; exact h32)]
    exact VG.Proof.MlKem.bytesAt_getD _ _ h32
  · rw [ite_eq_right h32]
    rcases (show j = 32 ∨ j = 33 by omega_using [hj, h32]) with rfl | rfl <;> simp [VG.Proof.MlKem.bytesAt_length]

/-- Byte `j` of the first 32 of the lanes is `ρ`'s. -/
theorem laneW_rho (s₀ : State) (k : Nat) {j : Nat} (hj : j < 32) :
    (laneW s₀ k (j / 8)).extractLsb' (8 * (j % 8)) 8 = s₀.mem (RHO s₀ + BitVec.ofNat 64 j) := by
  rw [laneW, ite_eq_left (by omega_using [hj] : j / 8 < 4)]
  exact (bytes_of_words (W := fun l => s₀.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * l)) 64) (n := 4)
    (fun _ _ => rfl) (by omega_using [hj])).symm

/-- The seed, from the first five lanes stored at `q`. -/
theorem seed_bytes {s₀ : State} {k : Nat} {m : Mem} {q : Addr}
    (h : ∀ l < 5, m.readW (q + BitVec.ofNat 64 (8 * l)) 64 = laneW s₀ k l) :
    Spec.Sha3.bytesAt m q 34 = B s₀ k := by
  refine VG.Proof.MlKem.bytesAt_eq (B_length s₀ k) fun j hj => ?_
  have eg : (B s₀ k)[j]'(by rw [B_length]; exact hj) = (B s₀ k).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
  rw [bytes_of_words h (by omega_using [hj]), eg, B_get s₀ k hj]
  by_cases h32 : j < 32
  · rw [ite_eq_left h32, laneW_rho s₀ k h32]
  · rw [ite_eq_right h32, laneW, ite_eq_right (by omega_using [h32] : ¬ j / 8 < 4),
      ite_eq_left (by omega_using [hj, h32] : j / 8 = 4)]
    rcases (show j = 32 ∨ j = 33 by omega_using [hj, h32]) with rfl | rfl
    · exact (lane4_lo _).1
    · exact (lane4_lo _).2

/-- The states before the first permutation: the padded seeds. -/
theorem st0_eq {s₀ : State} {k : Nat} (hi : (idx s₀ k).toNat < 65536) :
    (Vector.ofFn fun i : Fin 25 => laneW s₀ k i.val) = Proof.Sha3.Seed34.A0 (B s₀ k) := by
  apply Proof.Sha3.ext_bytes
  intro j hj
  rw [Proof.Sha3.Seed34.byteOf_A0 (B_length s₀ k) hj]
  have e : Proof.Sha3.byteOf (Vector.ofFn fun i : Fin 25 => laneW s₀ k i.val) j =
      (laneW s₀ k (j / 8)).extractLsb' (8 * (j % 8)) 8 := by
    simp only [Proof.Sha3.byteOf, getElem!_pos (Vector.ofFn fun i : Fin 25 => laneW s₀ k i.val) (j / 8)
      (by omega_using [hj]), Vector.getElem_ofFn]
  rw [e]
  by_cases h32 : j < 32
  · rw [ite_eq_left (by omega_using [h32] : j < 34), B_get s₀ k (by omega_using [h32]), ite_eq_left h32,
      laneW_rho s₀ k h32]
  · rw [laneW, ite_eq_right (by omega_using [h32] : ¬ j / 8 < 4)]
    by_cases h40 : j < 40
    · rw [ite_eq_left (by omega_using [h32, h40] : j / 8 = 4)]
      rcases (show j = 32 ∨ j = 33 ∨ 34 ≤ j by omega_using [h32]) with rfl | rfl | h
      · rw [ite_eq_left (by decide : 32 < 34), B_get s₀ k (by decide)]; exact (lane4_lo _).1
      · rw [ite_eq_left (by decide : 33 < 34), B_get s₀ k (by decide)]; exact (lane4_lo _).2
      · rw [lane4_hi _ hi (by omega_using [h, h40]) (Nat.mod_lt _ (by decide)), ite_eq_right (by omega_using [h] : ¬ j < 34)]
        by_cases e34 : j = 34
        · subst e34; rfl
        · rw [ite_eq_right (by omega_using [e34, h, h40] : ¬ j % 8 = 2), ite_eq_right e34,
            ite_eq_right (by omega_using [h40] : ¬ j = 167)]
    · rw [ite_eq_right (by omega_using [h40] : ¬ j / 8 = 4), ite_eq_right (by omega_using [h40] : ¬ j < 34),
        ite_eq_right (by omega_using [h40] : ¬ j = 34)]
      by_cases h20 : j / 8 = 20
      · rw [ite_eq_left h20, pad_byte _ (Nat.mod_lt _ (by decide))]
        by_cases e : j = 167
        · subst e; rfl
        · rw [ite_eq_right (by omega_using [e, h20] : ¬ j % 8 = 7), ite_eq_right e]
      · rw [ite_eq_right h20, ite_eq_right (by omega_using [h20] : ¬ j = 167)]
        exact BitVec.extractLsb'_zero ..

/-! ## The setup -/

theorem setup_eq : setup = [.load .d .r9 .r3 0, .load .d .r10 .r3 8, .load .d .r11 .r3 16, .load .d .r12 .r3 24,
    .oris .r7 .r7 0x1f, .oris .r8 .r8 0x1f, .li .r5 0, .li .r6 1, .lsl .r6 .r6 63] := rfl

/-- The registers hold the lanes' first values. -/
def Lanes (s₀ s : State) : Prop := ∀ k < 2, ∀ l < 25, s.gpr (laneReg k l) = laneW s₀ k l

theorem setup_ok {s₀ s : State} (hp : Pre s₀) (h : Env s₀ s) (g3 : s.gpr .r3 = RHO s₀)
    (g7 : s.gpr .r7 = s₀.gpr .r7) (g8 : s.gpr .r8 = s₀.gpr .r8)
    (hrho : ∀ i < 4, s.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * i)) 64 = s₀.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * i)) 64) :
    WP isa (.block setup) s fun s' => Env s₀ s' ∧ s'.mem = s.mem ∧ Lanes s₀ s' := by
  have r0 := rho_in hp (i := 0) (by decide)
  have r1 := rho_in hp (i := 1) (by decide)
  have r2 := rho_in hp (i := 2) (by decide)
  have r3 := rho_in hp (i := 3) (by decide)
  rw [← h.rd, ← h.wr] at r0 r1 r2 r3
  simp only [Nat.reduceMul, BitVec.add_zero] at r0 r1 r2 r3
  have hk : WP isa (.block setup) s fun s' =>
      s'.gpr .r9 = s.mem.readW (RHO s₀) 64 ∧ s'.gpr .r10 = s.mem.readW (RHO s₀ + BitVec.ofNat 64 8) 64 ∧
      s'.gpr .r11 = s.mem.readW (RHO s₀ + BitVec.ofNat 64 16) 64 ∧
      s'.gpr .r12 = s.mem.readW (RHO s₀ + BitVec.ofNat 64 24) 64 ∧
      s'.gpr .r7 = s₀.gpr .r7 ||| (0x1f : BitVec 16).setWidth 64 <<< 16 ∧
      s'.gpr .r8 = s₀.gpr .r8 ||| (0x1f : BitVec 16).setWidth 64 <<< 16 ∧
      s'.gpr .r5 = BitVec.ofNat 64 0 ∧ s'.gpr .r6 = BitVec.ofNat 64 1 <<< 63 ∧
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    rw [setup_eq]
    prun [exec_oris, g3, g7, g8, r0, r1, r2, r3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl | pres_tac
  refine WP.mono hk fun s' ⟨g9, g10, g11, g12, g7', g8', g5, g6, gp, m, rd, wr, sp⟩ =>
    ⟨h.regs hp m gp rd wr sp, m, fun k hk l hl => ?_⟩
  unfold laneReg laneW
  by_cases h4 : l < 4
  · rw [ite_eq_left h4, ite_eq_left h4, ← hrho l h4]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega_using [h4]) with rfl | rfl | rfl | rfl
    · rw [show w 0 = .r9 from rfl, g9, Nat.mul_zero, BitVec.add_zero]
    · exact g10
    · exact g11
    · exact g12
  · rw [ite_eq_right h4, ite_eq_right h4]
    by_cases e4 : l = 4
    · rw [ite_eq_left e4, ite_eq_left e4, idx]
      rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
      · exact g7'
      · exact g8'
    · rw [ite_eq_right e4, ite_eq_right e4]
      by_cases e20 : l = 20
      · rw [ite_eq_left e20, ite_eq_left e20]; exact g6
      · rw [ite_eq_right e20, ite_eq_right e20]; exact g5

/-! ## Stores of both states' lanes -/

/-- After the first `i` lanes of a block storing lane `l` of the two states
at `a l` and `b l` in `scratch`, within `len` bytes from `base`. -/
structure PInv (s₀ s₁ : State) (a b : Nat → Nat) (base len : Nat) (i : Nat) (s : State) : Prop where
  gpr : s.gpr = s₁.gpr
  lr : s.lr = s₁.lr
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  sp : s.sp = s₁.sp
  frame : Frame [⟨S s₀ + BitVec.ofNat 64 base, len⟩] s₁.mem s.mem
  val : ∀ l < i, s.mem.readW (S s₀ + BitVec.ofNat 64 (a l)) 64 = laneW s₀ 0 l ∧
    s.mem.readW (S s₀ + BitVec.ofNat 64 (b l)) 64 = laneW s₀ 1 l

theorem stores_ok {s₀ s₁ : State} (hp : Pre s₀) {a b : Nat → Nat} {base len N : Nat}
    (g31 : s₁.gpr .r31 = S s₀) (hwr : s₁.wr = s₀.wr) (hl : Lanes s₀ s₁) (hN : N ≤ 25)
    (ho : ∀ l < N, a l % 8 = 0 ∧ b l % 8 = 0 ∧ base ≤ a l ∧ a l + 8 ≤ base + len ∧ base ≤ b l ∧
      b l + 8 ≤ base + len)
    (hbl : base + len ≤ 4752)
    (hsep : ∀ l < N, ∀ j < N, (a j + 8 ≤ b l ∨ b l + 8 ≤ a j) ∧
      (j < l → (a j + 8 ≤ a l ∨ a l + 8 ≤ a j) ∧ (b j + 8 ≤ a l ∨ a l + 8 ≤ b j) ∧
        (b j + 8 ≤ b l ∨ b l + 8 ≤ b j))) :
    WP isa (.block ((List.range N).flatMap fun l =>
      [.store .d (laneReg 0 l) .r31 (a l), .store .d (laneReg 1 l) .r31 (b l)])) s₁
      (PInv s₀ s₁ a b base len N) := by
  refine wp_range_flatMap (M := isa) (PInv s₀ s₁ a b base len) (fun l s hlN h => ?_) N (Nat.le_refl _) s₁
    ⟨rfl, rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  obtain ⟨oa, ob, ba, ea, bb, eb⟩ := ho l hlN
  have fs := hp.fs
  have e : size = 4752 := rfl
  have ha : a l % 8 = 0 ∧ a l < 32768 := ⟨oa, by omega_using [ea, hbl]⟩
  have hb : b l % 8 = 0 ∧ b l < 32768 := ⟨ob, by omega_using [eb, hbl]⟩
  have ia : InRegions s.wr (S s₀ + BitVec.ofNat 64 (a l)) 8 := by
    rw [h.wr, hwr]; exact s_in hp (by omega_using [ea, hbl, e])
  have ib : InRegions s.wr (S s₀ + BitVec.ofNat 64 (b l)) 8 := by
    rw [h.wr, hwr]; exact s_in hp (by omega_using [eb, hbl, e])
  have v0 := hl 0 (by decide) l (by omega_using [hlN, hN])
  have v1 := hl 1 (by decide) l (by omega_using [hlN, hN])
  apply WP.of_runBlock
  rw [runBlock_cons, exec_std ha (by rw [h.gpr, g31]; exact ia), runStep_some, runBlock_cons,
    exec_std hb (by show InRegions s.wr _ 8; rw [h.gpr, g31]; exact ib), runStep_some, runBlock_nil]
  refine ⟨_, rfl, h.gpr, h.lr, h.rd, h.wr, h.sp, ?_, fun j hj => ?_⟩
  · simp only [h.gpr, g31]
    exact (h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains _ ba ea (by omega_using [hbl]))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ bb eb (by omega_using [hbl]))
  · simp only [h.gpr, g31, v0, v1]
    obtain ⟨s1, s2⟩ := hsep l hlN j (by omega_using [hj, hlN])
    by_cases ej : j = l
    · subst ej
      rw [readW_writeW_off _ _ _ s1 (by omega_using [ea, hbl]) (by omega_using [eb, hbl]), Mem.readW_writeW_self64,
        Mem.readW_writeW_self64]
      exact ⟨rfl, rfl⟩
    · obtain ⟨t1, t2, t3⟩ := s2 (by omega_using [hj, ej])
      obtain ⟨_, _, _, ea', _, eb'⟩ := ho j (by omega_using [hj, hlN])
      rw [readW_writeW_off _ _ _ s1 (by omega_using [ea', hbl]) (by omega_using [eb, hbl]),
        readW_writeW_off _ _ _ t1 (by omega_using [ea', hbl]) (by omega_using [ea, hbl]),
        readW_writeW_off _ _ _ t3 (by omega_using [eb', hbl]) (by omega_using [eb, hbl]),
        readW_writeW_off _ _ _ t2 (by omega_using [eb', hbl]) (by omega_using [ea, hbl])]
      exact h.val j (by omega_using [hj, ej])

/-! ## Entering: the seeds and the states -/

theorem stateX2_of {m : Mem} {s₀ : State} {k : Nat}
    (h : ∀ l < 25, m.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l + 8 * k)) 64 = laneW s₀ k l) :
    Proof.Sha3.stateX2At m (S s₀ + BitVec.ofNat 64 4096) k = Vector.ofFn fun i : Fin 25 => laneW s₀ k i.val := by
  apply Vector.ext
  intro i hi
  simp only [Proof.Sha3.stateX2At, Vector.getElem_ofFn]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4096 + 8 * (2 * i + k) = 4096 + 16 * i + 8 * k by omega_using []]
  exact h i hi

theorem seed_of {m : Mem} {s₀ : State} {k o : Nat}
    (h : ∀ l < 5, m.readW (S s₀ + BitVec.ofNat 64 (o + 8 * l)) 64 = laneW s₀ k l) :
    Spec.Sha3.bytesAt m (S s₀ + BitVec.ofNat 64 o) 34 = B s₀ k :=
  seed_bytes fun l hl => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h l hl

/-- What the function's first block leaves. -/
structure Entered (s₀ s : State) : Prop where
  env : Env s₀ s
  seed0 : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 4624) 34 = B s₀ 0
  seed1 : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 4664) 34 = B s₀ 1
  st : ∀ k < 2, Proof.Sha3.stateX2At s.mem (S s₀ + BitVec.ofNat 64 4096) k = Proof.Sha3.Seed34.A0 (B s₀ k)

theorem enter_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (save ++ (setup ++ (seeds ++ states)))) s₀ (Entered s₀) := by
  have fs := hp.fs
  rw [WP.block_append_iff]
  refine WP.mono (save_env hp) fun s₁ ⟨e₁, fr, g3, g7, g8⟩ => ?_
  rw [WP.block_append_iff]
  have hrho : ∀ i < 4, s₁.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * i)) 64 =
      s₀.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * i)) 64 := fun i hi =>
    fr.readW (Offset.contains_base (RHO s₀) (d := 8 * i) (n := 8) (k := 32) (by omega_using [hi])
        (by have := hp.frho; omega_using [hi]))
      (fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact hp.rho_s.sub_right (s_sub (by decide))) (by decide)
  refine WP.mono (setup_ok hp e₁ g3 g7 g8 hrho) fun s₂ ⟨e₂, _, hl₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (stores_ok (a := fun l => 4624 + 8 * l) (b := fun l => 4664 + 8 * l) (base := 4624) (len := 80) (N := 5)
    hp e₂.r31 e₂.wr hl₂ (by decide) (fun l hl => by omega_using [hl]) (by decide)
    (fun l hl j hj => ⟨by omega_using [hl, hj], fun h => ⟨by omega_using [h], by omega_using [hl, hj], by omega_using [h]⟩⟩))
    fun s₃ h₃ => ?_
  have e₃ : Env s₀ s₃ := e₂.frame hp h₃.frame (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact .inl (.inl ⟨4624, 80, by decide, rfl⟩))
    (fun r _ => by rw [h₃.gpr]) h₃.rd h₃.wr h₃.sp
  have hl₃ : Lanes s₀ s₃ := fun k hk l hl => by rw [h₃.gpr]; exact hl₂ k hk l hl
  refine WP.mono (stores_ok (a := fun l => 4096 + 16 * l) (b := fun l => 4096 + 16 * l + 8) (base := 4096) (len := 400)
    (N := 25) hp (by rw [h₃.gpr]; exact e₂.r31) (by rw [h₃.wr]; exact e₂.wr) hl₃ (Nat.le_refl _)
    (fun l hl => by omega_using [hl]) (by decide)
    (fun l hl j hj => ⟨by omega_using [hl, hj], fun h => ⟨by omega_using [h], by omega_using [h], by omega_using [h]⟩⟩))
    fun s₄ h₄ => ?_
  have fr₄ : Frame [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩] s₃.mem s₄.mem := h₄.frame
  have sd : ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 4096, 400⟩ : Region)], Region.Disjoint ⟨S s₀ + BitVec.ofNat 64 4624, 40⟩ r ∧
      Region.Disjoint ⟨S s₀ + BitVec.ofNat 64 4664, 40⟩ r := fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨s_disj hp (by decide) (by decide) (by decide), s_disj hp (by decide) (by decide) (by decide)⟩
  have keep : ∀ o, (o = 4624 ∨ o = 4664) → ∀ l < 5,
      s₄.mem.readW (S s₀ + BitVec.ofNat 64 (o + 8 * l)) 64 = s₃.mem.readW (S s₀ + BitVec.ofNat 64 (o + 8 * l)) 64 :=
    fun o ho l hl => fr₄.readW (Offset.contains (S s₀) (e := o) (k := 40) (d := o + 8 * l) (n := 8) (by omega_using [])
      (by omega_using [hl]) (by rcases ho with rfl | rfl <;> decide))
      (fun r hr => by rcases ho with rfl | rfl; exacts [(sd r hr).1, (sd r hr).2]) (by decide)
  refine ⟨e₃.frame hp fr₄ (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact .inl (.inl ⟨4096, 400, by decide, rfl⟩))
      (fun r _ => by rw [h₄.gpr]) h₄.rd h₄.wr h₄.sp,
    seed_of fun l hl => (keep 4624 (.inl rfl) l hl).trans (h₃.val l hl).1,
    seed_of fun l hl => (keep 4664 (.inr rfl) l hl).trans (h₃.val l hl).2, fun k hk => ?_⟩
  have hi : (idx s₀ k).toNat < 65536 := by
    rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
    · exact hp.i0
    · exact hp.i1
  rw [← st0_eq hi]
  refine stateX2_of fun l hl => ?_
  rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
  · exact (h₄.val l hl).1
  · exact (h₄.val l hl).2

/-! ## Calls -/

/-- A region a callee writes is within one we may write. -/
theorem wr_sub {s₀ s : State} (hp : Pre s₀) (h : Env s₀ s) {r : Region} (hr : Wr s₀ r) :
    ∃ r' ∈ s.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
  rw [h.wr, hp.wr]
  rcases hr with ⟨o, n, ho, rfl⟩ | rfl | rfl
  · exact ⟨⟨S s₀, size⟩, by simp, o, rfl, by simp only [size]; omega_using [ho]⟩
  · exact ⟨polyRegion (O0 s₀), by simp, 0, (BitVec.add_zero _).symm, by simp⟩
  · exact ⟨polyRegion (O1 s₀), by simp, 0, (BitVec.add_zero _).symm, by simp⟩

/-- What a callee reads and writes is ours. -/
theorem covers_of {s₀ s : State} (hp : Pre s₀) (h : Env s₀ s) {rd wr : List Region}
    (hrd : ∀ r ∈ rd, ∃ o n, o + n ≤ 4704 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩) (hwr : ∀ r ∈ wr, Wr s₀ r) :
    Covers (rd ++ wr) (s.rd ++ s.wr) ∧ Covers wr s.wr := by
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => wr_sub hp h (hwr r hr)⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r', h₁, h₂⟩ := wr_sub hp h (.inl (hrd r hr))
    exact ⟨r', List.mem_append_right _ h₁, h₂⟩
  · obtain ⟨r', h₁, h₂⟩ := wr_sub hp h (hwr r hr)
    exact ⟨r', List.mem_append_right _ h₁, h₂⟩

/-- A call of verified code using at most 48 bytes of stack, reading parts
of `scratch` below the saved registers and writing what `Wr` allows:
afterwards `Env` holds again, memory changed only within what it writes and
the stack below the stack pointer, and the callee's postcondition holds. -/
theorem call_ok {s₀ s : State} (hp : Pre s₀) (h : Env s₀ s) {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hd : sdepth c ≤ 48) {rd wr : List Region} (hpre : k.pre (s.callEntry.withRegions rd wr))
    (hrd : ∀ r ∈ rd, ∃ o n, o + n ≤ 4704 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩)
    (hwr : ∀ r ∈ wr, Wr s₀ r) {Q : State → Prop}
    (hQ : ∀ s', Env s₀ s' → Frame (wr ++ [STK s₀]) s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      k.post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call n c) s Q := by
  obtain ⟨hc, hw⟩ := covers_of hp h hrd hwr
  refine WP.callAny hv hpre hc hw (fun s' hrd' hwr' hsp' hf hcs hpost => ?_) (by omega_using [hd])
  have hsp48 := hp.sp48
  have hf' : Frame (wr ++ [STK s₀]) s.mem s'.mem := by
    refine Frame.sub hf fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
    · rw [List.mem_singleton] at hr; subst hr
      refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      rw [h.sp]
      exact below_sub hd (by omega_using [])
  refine hQ s' (h.frame hp hf' (fun r hr => ?_) hcs hrd' hwr' hsp') hf' hcs hpost
  rcases List.mem_append.mp hr with hr | hr
  · exact .inl (hwr r hr)
  · rw [List.mem_singleton] at hr; exact .inr hr

theorem x2_sdepth : sdepth Impl.Sha3.PPC64LE.X2.code ≤ 48 := by lit_decide

/-- The permutation's precondition, from its arguments. -/
theorem x2_pre {s₀ s : State} (hp : Pre s₀) (g3 : s.gpr .r3 = S s₀ + BitVec.ofNat 64 4096)
    (g4 : s.gpr .r4 = S s₀ + BitVec.ofNat 64 4496) :
    Proof.Sha3.PPC64LE.X2.x2K.pre (s.callEntry.withRegions []
      [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩]) := by
  have c3 := gpr_ce s [] [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩]
    (by decide : Reg.r3 ∉ linkRegs)
  have c4 := gpr_ce s [] [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩]
    (by decide : Reg.r4 ∉ linkRegs)
  refine ⟨rfl, ?_, ?_⟩
  · simp only [State.withRegions_wr, c3, c4, g3, g4, Proof.Sha3.PPC64LE.X2.pairR, Proof.Sha3.PPC64LE.X2.scrR]
  · simp only [c3, c4, g3, g4, Proof.Sha3.PPC64LE.X2.pairR, Proof.Sha3.PPC64LE.X2.scrR]
    exact s_disj hp (by decide) (by decide) (by decide)

theorem x2_wr {s₀ : State} :
    ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 4096, 400⟩ : Region), ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩], Wr s₀ r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl ⟨4096, 400, by decide, rfl⟩
  · exact .inl ⟨4496, 128, by decide, rfl⟩

/-- A permutation of both states. -/
theorem x2_call {s₀ s : State} (hp : Pre s₀) (h : Env s₀ s) (g3 : s.gpr .r3 = S s₀ + BitVec.ofNat 64 4096)
    (g4 : s.gpr .r4 = S s₀ + BitVec.ofNat 64 4496) :
    WP isa (.call Impl.Sha3.PPC64LE.X2.name Impl.Sha3.PPC64LE.X2.code) s fun s' => Env s₀ s' ∧
      Frame [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩, STK s₀] s.mem s'.mem ∧
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧
      ∀ k < 2, Proof.Sha3.stateX2At s'.mem (S s₀ + BitVec.ofNat 64 4096) k =
        Spec.Sha3.keccakF (Proof.Sha3.stateX2At s.mem (S s₀ + BitVec.ofNat 64 4096) k) := by
  have c3 := gpr_ce s [] [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩]
    (by decide : Reg.r3 ∉ linkRegs)
  refine call_ok hp h (k := Proof.Sha3.PPC64LE.X2.x2K) Proof.Sha3.PPC64LE.X2.code_ok x2_sdepth
    (rd := []) (wr := [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩]) (x2_pre hp g3 g4)
    (fun r hr => absurd hr List.not_mem_nil) x2_wr fun s' he hf hcs hpost => ⟨he, hf, hcs, ?_⟩
  · obtain ⟨p0, p1⟩ := hpost
    simp only [State.withRegions_mem, State.callEntry_mem, c3, g3] at p0 p1
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
    · exact p0
    · exact p1

/-! ## The XOF output -/

/-- After copying the first `i` lanes of each state to the outputs at
`scratch + o` and `scratch + o + 2048`. -/
structure CInv (s₀ s₁ : State) (o : Nat) (i : Nat) (s : State) : Prop where
  gpr : ∀ r, r ≠ .r9 → r ≠ .r10 → s.gpr r = s₁.gpr r
  lr : s.lr = s₁.lr
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  sp : s.sp = s₁.sp
  frame : Frame [⟨S s₀ + BitVec.ofNat 64 o, 168⟩, ⟨S s₀ + BitVec.ofNat 64 (o + 2048), 168⟩] s₁.mem s.mem
  val : ∀ l < i, s.mem.readW (S s₀ + BitVec.ofNat 64 (o + 8 * l)) 64 =
      s₁.mem.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l)) 64 ∧
    s.mem.readW (S s₀ + BitVec.ofNat 64 (o + (2048 + 8 * l))) 64 =
      s₁.mem.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l + 8)) 64

theorem copy_ok {s₀ s₁ : State} (hp : Pre s₀) {o : Nat} (ho' : o + 2048 + 168 ≤ 4096)
    (g31 : s₁.gpr .r31 = S s₀) (g29 : s₁.gpr .r29 = S s₀ + BitVec.ofNat 64 o) (hwr : s₁.wr = s₀.wr) :
    WP isa (.block ((List.range 21).flatMap copyLane)) s₁ (CInv s₀ s₁ o 21) := by
  refine wp_range_flatMap (M := isa) (CInv s₀ s₁ o) (fun l s hl h => ?_) 21 (Nat.le_refl _) s₁
    ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have fs := hp.fs
  have e : size = 4752 := rfl
  have h31 : s.gpr .r31 = S s₀ := (h.gpr _ (by decide) (by decide)).trans g31
  have h29 : s.gpr .r29 = S s₀ + BitVec.ofNat 64 o := (h.gpr _ (by decide) (by decide)).trans g29
  have wi : ∀ d, d + 8 ≤ 4752 → InRegions s.wr (S s₀ + BitVec.ofNat 64 d) 8 := fun d hd => by
    rw [h.wr, hwr]; exact s_in hp (by omega_using [hd, e])
  have ri : ∀ d, d + 8 ≤ 4752 → InRegions (s.rd ++ s.wr) (S s₀ + BitVec.ofNat 64 d) 8 := fun d hd => by
    obtain ⟨r, hr, hc⟩ := wi d hd; exact ⟨r, List.mem_append_right _ hr, hc⟩
  have i1 := ri (4096 + 16 * l) (by omega_using [hl])
  have i2 := ri (4096 + 16 * l + 8) (by omega_using [hl])
  have i3 := wi (o + 8 * l) (by omega_using [hl, ho'])
  have i4 := wi (o + (2048 + 8 * l)) (by omega_using [hl, ho'])
  have o1 : (4096 + 16 * l) % 8 = 0 ∧ 4096 + 16 * l < 32768 := by omega_using [hl]
  have o2 : (4096 + 16 * l + 8) % 8 = 0 ∧ 4096 + 16 * l + 8 < 32768 := by omega_using [hl]
  have o3 : (8 * l) % 8 = 0 ∧ 8 * l < 32768 := by omega_using [hl]
  have o4 : (2048 + 8 * l) % 8 = 0 ∧ 2048 + 8 * l < 32768 := by omega_using [hl]
  have keep : ∀ d, 4096 ≤ d → d + 8 ≤ 4496 →
      s.mem.readW (S s₀ + BitVec.ofNat 64 d) 64 = s₁.mem.readW (S s₀ + BitVec.ofNat 64 d) 64 := fun d h₁ h₂ =>
    h.frame.readW (Offset.contains (S s₀) (e := 4096) (k := 400) h₁ (by omega_using [h₂]) (by decide)) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact s_disj hp (by omega_using [ho']) (by decide) (by omega_using [ho', e])
      · exact s_disj hp (by omega_using [ho']) (by decide) (by omega_using [ho', e])) (by decide)
  prun [copyLane, Pair.oSt, Pair.oScr1, h31, h29, Offset.add_add, i1, i2, i3, i4, o1, o2, o3, o4]
  rw [keep _ (by omega_using []) (by omega_using [hl]), keep _ (by omega_using []) (by omega_using [hl])]
  refine ⟨fun r h9 h10 => ?_, h.lr, h.rd, h.wr, h.sp, ?_, fun j hj => ?_⟩
  · simp only [RegUpd.gpr_write_of_ne _ _ h9, RegUpd.gpr_write_of_ne _ _ h10]
    exact h.gpr r h9 h10
  · exact (h.frame.writeW (List.mem_cons_self ..) _ (Offset.contains (S s₀) (by omega_using [])
      (by omega_using [hl]) (by omega_using [ho']))).writeW (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
      (Offset.contains (S s₀) (by omega_using []) (by omega_using [hl]) (by omega_using [ho']))
  · by_cases ej : j = l
    · subst ej
      rw [readW_writeW_off _ _ _ (by omega_using []) (by omega_using [hl, ho']) (by omega_using [hl, ho']),
        Mem.readW_writeW_self64, Mem.readW_writeW_self64]
      exact ⟨rfl, rfl⟩
    · have hj' : j < l := by omega_using [hj, ej]
      rw [readW_writeW_off _ _ _ (by omega_using [hj', hl]) (by omega_using [hj', hl, ho']) (by omega_using [hl, ho']),
        readW_writeW_off _ _ _ (by omega_using [hj', hl]) (by omega_using [hj', hl, ho']) (by omega_using [hl, ho']),
        readW_writeW_off _ _ _ (by omega_using [hj', hl]) (by omega_using [hj', hl, ho']) (by omega_using [hl, ho']),
        readW_writeW_off _ _ _ (by omega_using [hj', hl]) (by omega_using [hj', hl, ho']) (by omega_using [hl, ho'])]
      exact h.val j hj'

/-- Lane `l` of state `k`, where the code loads it. -/
theorem lane_read (m : Mem) (s₀ : State) {k l : Nat} (hl : l < 25) :
    (Proof.Sha3.stateX2At m (S s₀ + BitVec.ofNat 64 4096) k)[l]! =
      m.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l + 8 * k)) 64 := by
  rw [getElem!_pos _ l hl]
  simp only [Proof.Sha3.stateX2At, Vector.getElem_ofFn]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4096 + 8 * (2 * l + k) = 4096 + 16 * l + 8 * k by omega_using []]

/-- Bytes in memory that are the XOF's. -/
theorem bytes_xof {m : Mem} {p : Addr} {Bs : List Byte} {n : Nat}
    (h : ∀ q < n, m (p + BitVec.ofNat 64 q) = VG.Proof.MlKem.xofByte Bs q) :
    Spec.Sha3.bytesAt m p n = xof Bs n :=
  VG.Proof.MlKem.bytesAt_eq (VG.Proof.MlKem.xof_length Bs n) fun q hq => by
    rw [h q hq, ← VG.Proof.MlKem.xof_getD Bs hq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [VG.Proof.MlKem.xof_length]; exact hq), Option.getD_some]

/-- A block of stream `k`'s output, from its state after `h + 1` permutations. -/
theorem out_step {s₀ : State} {m₂ m₃ : Mem} {h k : Nat}
    (hst : Proof.Sha3.stateX2At m₂ (S s₀ + BitVec.ofNat 64 4096) k =
      Proof.Sha3.iterF (h + 1) (Proof.Sha3.Seed34.A0 (B s₀ k)))
    (hv : ∀ l < 21, m₃.readW (S s₀ + BitVec.ofNat 64 (840 + 168 * h + 2048 * k + 8 * l)) 64 =
      m₂.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l + 8 * k)) 64)
    (hprev : Spec.Sha3.bytesAt m₃ (S s₀ + BitVec.ofNat 64 (840 + 2048 * k)) (168 * h) = xof (B s₀ k) (168 * h)) :
    Spec.Sha3.bytesAt m₃ (S s₀ + BitVec.ofNat 64 (840 + 2048 * k)) (168 * (h + 1)) = xof (B s₀ k) (168 * (h + 1)) := by
  refine bytes_xof fun q hq => ?_
  by_cases hq' : q < 168 * h
  · rw [← VG.Proof.MlKem.bytesAt_getD m₃ _ hq', hprev, VG.Proof.MlKem.xof_getD _ hq']
  · obtain ⟨p', rfl⟩ : ∃ p', q = 168 * h + p' := ⟨q - 168 * h, by omega_using [hq']⟩
    have hp' : p' < 168 := by omega_using [hq]
    rw [Proof.Sha3.Seed34.xofByte_A0 (B_length s₀ k) hp', ← hst, Offset.add_add,
      show 840 + 2048 * k + (168 * h + p') = (840 + 168 * h + 2048 * k) + p' by omega_using [], ← Offset.add_add,
      bytes_of_words (m := m₃) (q := S s₀ + BitVec.ofNat 64 (840 + 168 * h + 2048 * k)) (W := fun l => (Proof.Sha3.stateX2At m₂ (S s₀ + BitVec.ofNat 64 4096) k)[l]!) (n := 21)
        (fun l hl => by rw [Offset.add_add, lane_read _ _ (by omega_using [hl])]; exact hv l hl) (by omega_using [hp'])]
    rfl

/-- After `h` blocks of each stream. -/
structure XInv (s₀ : State) (nb h : Nat) (s : State) : Prop where
  env : Env s₀ s
  seed0 : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 4624) 34 = B s₀ 0
  seed1 : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 4664) 34 = B s₀ 1
  st : ∀ k < 2, Proof.Sha3.stateX2At s.mem (S s₀ + BitVec.ofNat 64 4096) k =
    Proof.Sha3.iterF h (Proof.Sha3.Seed34.A0 (B s₀ k))
  r29 : s.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + 168 * h)
  r30 : s.gpr .r30 = BitVec.ofNat 64 (nb - h)
  out : ∀ k < 2, Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 (840 + 2048 * k)) (168 * h) = xof (B s₀ k) (168 * h)
  hh : h ≤ nb

/-- Bytes of `scratch` through writes of other parts of it, and of the stack. -/
theorem sbytes_frame {s₀ : State} (hp : Pre s₀) {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {o n : Nat}
    (hn : o + n ≤ 4752)
    (hrs : ∀ r ∈ rs, r = STK s₀ ∨ ∃ o' n', (o + n ≤ o' ∨ o' + n' ≤ o) ∧ o' + n' ≤ 4752 ∧
      r = ⟨S s₀ + BitVec.ofNat 64 o', n'⟩) :
    Spec.Sha3.bytesAt m' (S s₀ + BitVec.ofNat 64 o) n = Spec.Sha3.bytesAt m (S s₀ + BitVec.ofNat 64 o) n := by
  have e : size = 4752 := rfl
  refine VG.Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by omega_using [hn])
  rcases hrs r hr with rfl | ⟨o', n', h₁, h₂, rfl⟩
  · exact (hp.b_s.sub_right (s_sub (by omega_using [hn, e]))).symm
  · exact s_disj hp h₁ (by omega_using [hn, e]) (by omega_using [h₂, e])

/-- What the permutation writes. -/
theorem x2_regions {s₀ : State} {o n : Nat} (h : o + n ≤ 4096 ∨ 4624 ≤ o) :
    ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 4096, 400⟩ : Region), ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩, STK s₀],
    r = STK s₀ ∨ ∃ o' n', (o + n ≤ o' ∨ o' + n' ≤ o) ∧ o' + n' ≤ 4752 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o', n'⟩ := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr ⟨4096, 400, by omega_using [h], by decide, rfl⟩
  · exact .inr ⟨4496, 128, by omega_using [h], by decide, rfl⟩
  · exact .inl rfl

/-- What a copy writes. -/
theorem copy_regions {s₀ : State} {o n c : Nat} (hc : c + 2048 + 168 ≤ 4096)
    (h : (o + n ≤ c ∨ c + 168 ≤ o) ∧ (o + n ≤ c + 2048 ∨ c + 2048 + 168 ≤ o)) :
    ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 c, 168⟩ : Region), ⟨S s₀ + BitVec.ofNat 64 (c + 2048), 168⟩],
    r = STK s₀ ∨ ∃ o' n', (o + n ≤ o' ∨ o' + n' ≤ o) ∧ o' + n' ≤ 4752 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o', n'⟩ := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inr ⟨c, 168, h.1, by omega_using [hc], rfl⟩
  · exact .inr ⟨c + 2048, 168, h.2, by omega_using [hc], rfl⟩

theorem args_ok {s₀ s : State} (hp : Pre s₀) (h : Env s₀ s) :
    WP isa (.block [.addi .r3 .r31 oSt, .addi .r4 .r31 oX2]) s fun s' => Env s₀ s' ∧ s'.mem = s.mem ∧
      s'.gpr .r3 = S s₀ + BitVec.ofNat 64 4096 ∧ s'.gpr .r4 = S s₀ + BitVec.ofNat 64 4496 ∧
      s'.gpr .r29 = s.gpr .r29 ∧ s'.gpr .r30 = s.gpr .r30 := by
  have hk : WP isa (.block [.addi .r3 .r31 oSt, .addi .r4 .r31 oX2]) s fun s' => s'.mem = s.mem ∧
      s'.gpr .r3 = S s₀ + BitVec.ofNat 64 4096 ∧ s'.gpr .r4 = S s₀ + BitVec.ofNat 64 4496 ∧
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    prun [Pair.oSt, Pair.oX2, h.r31]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl | pres_tac
  refine WP.mono hk fun s' ⟨m, g3, g4, gp, rd, wr, sp⟩ =>
    ⟨h.regs hp m gp rd wr sp, m, g3, g4, gp _ (by decide), gp _ (by decide)⟩

/-- The count of blocks left, one less. -/
theorem ofNat_pred {a b : Nat} (h : b < a) :
    BitVec.ofNat 64 (a - b) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (a - (b + 1)) := by
  rw [show a - b = (a - (b + 1)) + 1 by omega_using [h], ← BitVec.ofNat_add_ofNat, BitVec.add_sub_cancel]

theorem step_regs {s₀ s : State} (h : Env s₀ s) {nb h' : Nat} (hh : h' < nb)
    (g29 : s.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + 168 * h')) (g30 : s.gpr .r30 = BitVec.ofNat 64 (nb - h')) :
    WP isa (.block [.addi .r29 .r29 168, .subi .r30 .r30 1]) s fun s' => Env s₀ s' ∧ s'.mem = s.mem ∧
      s'.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + 168 * (h' + 1)) ∧
      s'.gpr .r30 = BitVec.ofNat 64 (nb - (h' + 1)) := by
  have e30 := ofNat_pred hh
  have e29 : S s₀ + BitVec.ofNat 64 (840 + 168 * h') + BitVec.ofNat 64 168 =
      S s₀ + BitVec.ofNat 64 (840 + 168 * (h' + 1)) := Offset.add_add_eq _ (by omega_using [])
  have hk : WP isa (.block [.addi .r29 .r29 168, .subi .r30 .r30 1]) s fun s' => s'.mem = s.mem ∧
      s'.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + 168 * (h' + 1)) ∧
      s'.gpr .r30 = BitVec.ofNat 64 (nb - (h' + 1)) ∧
      (∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    prun [g29, g30, e29, e30]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl |
      (intro r _ a b; simp only [RegUpd.gpr_write_of_ne _ _ a, RegUpd.gpr_write_of_ne _ _ b])
  refine WP.mono hk fun s' ⟨m, g29', g30', gp, rd, wr, sp⟩ => ⟨?_, m, g29', g30'⟩
  exact ⟨(gp _ (by decide) (by decide) (by decide)).trans h.r27, (gp _ (by decide) (by decide) (by decide)).trans h.r28,
    (gp _ (by decide) (by decide) (by decide)).trans h.r31, rd.trans h.rd, wr.trans h.wr, sp.trans h.sp,
    fun r hr a b c d e => (gp r hr c d).trans (h.cs r hr a b c d e), m ▸ h.s27, m ▸ h.s28, m ▸ h.s29, m ▸ h.s30,
    m ▸ h.s31, m ▸ h.slr⟩

theorem pres_r9 : ∀ r ∈ preserved, r ≠ .r9 ∧ r ≠ .r10 := by decide

/-- A permutation of both states and a block of each stream. -/
theorem body_ok {s₀ s : State} (hp : Pre s₀) {nb h : Nat} (hnb : nb ≤ 7) (hh : h < nb) (hx : XInv s₀ nb h s) :
    WP isa xofBody s fun s' => XInv s₀ nb (h + 1) s' ∧ (s'.gpr .r30 != 0) = decide (h + 1 ≠ nb) := by
  refine WP.seq (WP.mono (args_ok hp hx.env) fun s₁ ⟨e₁, m₁, g3, g4, g29, g30⟩ => WP.seq ?_)
  refine WP.mono (x2_call hp e₁ g3 g4) fun s₂ ⟨e₂, f₂, gp₂, st₂⟩ => ?_
  rw [WP.block_append_iff]
  have g29' : s₂.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + 168 * h) := (gp₂ _ (by decide)).trans (g29.trans hx.r29)
  have g30' : s₂.gpr .r30 = BitVec.ofNat 64 (nb - h) := (gp₂ _ (by decide)).trans (g30.trans hx.r30)
  have hc : 840 + 168 * h + 2048 + 168 ≤ 4096 := by omega_using [hh, hnb]
  refine WP.mono (copy_ok hp (o := 840 + 168 * h) hc e₂.r31 g29' e₂.wr) fun s₃ c₃ => ?_
  have e₃ : Env s₀ s₃ := e₂.frame hp c₃.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inl (.inl ⟨_, 168, by omega_using [hc], rfl⟩)
      · exact .inl (.inl ⟨_, 168, by omega_using [hc], rfl⟩))
    (fun r hr => c₃.gpr r (pres_r9 r hr).1 (pres_r9 r hr).2) c₃.rd c₃.wr c₃.sp
  refine WP.mono (step_regs e₃ hh ((c₃.gpr _ (by decide) (by decide)).trans g29')
    ((c₃.gpr _ (by decide) (by decide)).trans g30')) fun s₄ ⟨e₄, m₄, g29'', g30''⟩ => ⟨⟨e₄, ?_, ?_, ?_, g29'', g30'', ?_, by omega_using [hh]⟩, ?_⟩
  · rw [m₄, sbytes_frame hp c₃.frame (o := 4624) (n := 34) (by decide) (copy_regions hc (by omega_using [hh, hnb])),
      sbytes_frame hp f₂ (o := 4624) (n := 34) (by decide) (x2_regions (by decide)), m₁]
    exact hx.seed0
  · rw [m₄, sbytes_frame hp c₃.frame (o := 4664) (n := 34) (by decide) (copy_regions hc (by omega_using [hh, hnb])),
      sbytes_frame hp f₂ (o := 4664) (n := 34) (by decide) (x2_regions (by decide)), m₁]
    exact hx.seed1
  · intro k hk
    have e : size = 4752 := rfl
    rw [m₄, Proof.Sha3.PPC64LE.X2.stateX2_frame c₃.frame (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact s_disj hp (by omega_using [hc]) (by decide) (by omega_using [hc, e])) hk,
      st₂ k hk, m₁, hx.st k hk]
    rfl
  · intro k hk
    have hst : Proof.Sha3.stateX2At s₂.mem (S s₀ + BitVec.ofNat 64 4096) k =
        Proof.Sha3.iterF (h + 1) (Proof.Sha3.Seed34.A0 (B s₀ k)) := by
      rw [st₂ k hk, m₁, hx.st k hk]; rfl
    rw [m₄]
    refine out_step hst (fun l hl => ?_) ?_
    · rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
      · exact (c₃.val l hl).1
      · rw [show 840 + 168 * h + 2048 * 1 + 8 * l = 840 + 168 * h + (2048 + 8 * l) by omega_using []]
        exact (c₃.val l hl).2
    · have hk' : 840 + 2048 * k + 168 * h ≤ 4752 := by omega_using [hk, hh, hnb]
      rw [sbytes_frame hp c₃.frame (o := 840 + 2048 * k) (n := 168 * h) hk' (copy_regions hc (by omega_using [hk, hh, hnb])),
        sbytes_frame hp f₂ (o := 840 + 2048 * k) (n := 168 * h) hk' (x2_regions (by omega_using [hk, hh, hnb])), m₁]
      exact hx.out k hk
  · rw [g30'']
    exact (by decide : ∀ n < 8, ∀ h < n, (BitVec.ofNat 64 (n - (h + 1)) != 0) = decide (h + 1 ≠ n)) nb
      (by omega_using [hnb]) h hh

/-- The XOF's first three blocks of each stream. -/
theorem xinit_ok {s₀ s : State} {nb : Nat} (hnb : nb ≤ 7) (h : Entered s₀ s) :
    WP isa (.block [.addi .r29 .r31 840, .li .r30 nb]) s (XInv s₀ nb 0) := by
  have hk : WP isa (.block [.addi .r29 .r31 840, .li .r30 nb]) s fun s' => s'.mem = s.mem ∧
      s'.gpr .r29 = S s₀ + BitVec.ofNat 64 840 ∧ s'.gpr .r30 = BitVec.ofNat 64 nb ∧
      (∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    have hl : nb < 2 ^ 15 := by omega_using [hnb]
    prun [h.env.r31, hl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl |
      (intro r _ a b; simp only [RegUpd.gpr_write_of_ne _ _ a, RegUpd.gpr_write_of_ne _ _ b])
  refine WP.mono hk fun s₁ ⟨m, g29, g30, gp, rd, wr, sp⟩ => ?_
  have e := h.env
  have e₁ : Env s₀ s₁ := ⟨(gp _ (by decide) (by decide) (by decide)).trans e.r27,
    (gp _ (by decide) (by decide) (by decide)).trans e.r28, (gp _ (by decide) (by decide) (by decide)).trans e.r31,
    rd.trans e.rd, wr.trans e.wr, sp.trans e.sp, fun r hr a b c d f => (gp r hr c d).trans (e.cs r hr a b c d f),
    m ▸ e.s27, m ▸ e.s28, m ▸ e.s29, m ▸ e.s30, m ▸ e.s31, m ▸ e.slr⟩
  exact ⟨e₁, m ▸ h.seed0, m ▸ h.seed1, fun k hk => by rw [m, h.st k hk]; rfl, g29, g30,
    fun k _ => by
      rw [List.eq_nil_of_length_eq_zero (VG.Proof.MlKem.bytesAt_length _ _ _),
        List.eq_nil_of_length_eq_zero (VG.Proof.MlKem.xof_length _ _)], Nat.zero_le _⟩

theorem xof_ok {s₀ s : State} (hp : Pre s₀) {nb : Nat} (hnb0 : 0 < nb) (hnb : nb ≤ 7) (h : Entered s₀ s) :
    WP isa (xofN nb) s (XInv s₀ nb nb) :=
  WP.seq (WP.mono (xinit_ok hnb h) fun _ h₀ =>
    wp_loop_nz (XInv s₀ nb) (N := nb) hnb0 (fun _ hi _ hs => body_ok hp hnb hi hs) (fun _ h => h) h₀)

/-! ## Sampling each stream -/

/-- `vg_mlkem_sample_ntt_from`'s contract: `vg_mlkem_sample_ntt`'s, from the
XOF output already in `scratch`. -/
def kFrom : Contract isa := mkK Sample.PreFrom
  (fun s₀ s => s.gpr .r3 = (if (sampleNTT 280 (Sample.B s₀)).isSome then 1 else 0) ∧
    ∀ a, sampleNTT 280 (Sample.B s₀) = some a → PolyIs s.mem (Sample.A s₀) a)
  (fun a b => regsEq [.r3, .r4, .r5] a b ∧ Sample.B a = Sample.B b)

theorem kFrom_ok : ∀ s, kFrom.pre s → ∃ t s', Exec isa sampleFrom s t s' ∧ abiPreserved s s' ∧ kFrom.post s s' :=
  mkK_ok fun s₀ hp => WP.mono (Sample.correctFrom hp) fun s h => ⟨h.pres, h.sp, h.lr, by
    by_cases hl : (Sample.Ls s₀ 280).length = 256
    · have e : sampleNTT 280 (Sample.B s₀) = some (VG.Proof.MlKem.toPoly (Sample.Ls s₀ 280)) :=
        VG.Proof.MlKem.sampleNTT_of_full (Nat.le_refl _) (by rw [VG.Proof.MlKem.n_eq]; exact hl)
      refine ⟨by rw [h.r3, ite_eq_left hl, e]; rfl, fun a ha => ?_⟩
      rw [e, Option.some.injEq] at ha; subst ha
      exact Sample.polyAt_toPoly (by rw [VG.Proof.MlKem.n_eq]; exact hl) h.coeff
    · have e : sampleNTT 280 (Sample.B s₀) = none :=
        VG.Proof.MlKem.sampleNTT_none (by rw [VG.Proof.MlKem.n_eq]; exact hl)
      refine ⟨by rw [h.r3, ite_eq_right hl, e]; rfl, fun a ha => ?_⟩
      rw [e] at ha; cases ha⟩

theorem from_sdepth : sdepth sampleFrom ≤ 48 := by lit_decide

/-- A sampler from the XOF output already in its working space, which the
function calls on each stream, as `vg_mlkem_sample_ntt_from`: the seed in
`r3`, the output in `r4`, its working space of 2048 bytes in `r5`, with the
first `168 nb` bytes of the seed's XOF at `r5 + 840` (`Sample.Pre`); what its
result in `r3` (`R`) and its output (`P`) say of the seed, and its contract. -/
structure FromFn where
  name : String
  code : Prog isa
  nb : Nat
  nb_pos : 0 < nb
  nb_le : nb ≤ 7
  R : List Byte → BitVec 64 → Prop
  P : List Byte → Mem → Addr → Prop
  P_frame : ∀ {B : List Byte} {m m' : Mem} {O : Addr} {rs : List Region}, Frame rs m m' →
    (∀ r ∈ rs, (polyRegion O).Disjoint r) → P B m O → P B m' O
  k : Contract isa
  k_ok : ∀ s, k.pre s → ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ k.post s s'
  depth : sdepth code ≤ 48
  view : ∀ V, Sample.Pre V →
    Spec.Sha3.bytesAt V.mem (Sample.S V + BitVec.ofNat 64 840) (168 * nb) = xof (Sample.B V) (168 * nb) → k.pre V
  post : ∀ V V', k.pre V → k.post V V' → R (Sample.B V) (V'.gpr .r3) ∧ P (Sample.B V) V'.mem (Sample.A V)

/-- `vg_mlkem_sample_ntt_from`, on three blocks of each stream. -/
def mlkemFrom : FromFn where
  name := "vg_mlkem_sample_ntt_from"
  code := sampleFrom
  nb := 3
  nb_pos := by decide
  nb_le := by decide
  R B r := r = if (sampleNTT 280 B).isSome then 1 else 0
  P B m O := ∀ a, sampleNTT 280 B = some a → PolyIs m O a
  P_frame hf hd h a ha := VG.Proof.MlKem.polyIs_frame hf hd (h a ha)
  k := kFrom
  k_ok := kFrom_ok
  depth := from_sdepth
  view _ hp hb := ⟨hp, hb⟩
  post _ _ _ h := h

/-- A part of `scratch` does not wrap around. -/
theorem s_fit {s₀ : State} (hp : Pre s₀) {o n : Nat} (h : o + n ≤ size) (hn : 0 < n) :
    (S s₀ + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by
  have := hp.fs
  have e : size = 4752 := rfl
  rw [Offset.toNat_add_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega_using [h, e]),
    Nat.mod_eq_of_lt (by omega_using [h, e, this, hn])]
  omega_using [h, e, this]

/-- The regions of `vg_mlkem_sample_ntt_from`'s call: the seed at
`scratch + so`, the output `O` and the working space at `scratch + sc`. -/
abbrev fromRd (s₀ : State) (so : Nat) : List Region := [⟨S s₀ + BitVec.ofNat 64 so, 34⟩]
abbrev fromWr (s₀ : State) (sc : Nat) (O : Addr) : List Region :=
  [polyRegion O, ⟨S s₀ + BitVec.ofNat 64 sc, 2048⟩]

/-- What a call of `vg_mlkem_sample_ntt_from` needs of the caller. -/
structure FromArgs (s₀ s : State) (so sc : Nat) (O : Addr) (L : Nat) : Prop where
  hso : so + 34 ≤ 4704
  hsc : sc + 2048 ≤ 4704
  hsep : so + 34 ≤ sc ∨ sc + 2048 ≤ so
  hO : O = O0 s₀ ∨ O = O1 s₀
  g3 : s.gpr .r3 = S s₀ + BitVec.ofNat 64 so
  g4 : s.gpr .r4 = O
  g5 : s.gpr .r5 = S s₀ + BitVec.ofNat 64 sc
  buf : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 (sc + 840)) L =
    xof (Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) 34) L

theorem FromArgs.wr {s₀ s : State} {so sc : Nat} {O : Addr} {L : Nat} (ha : FromArgs s₀ s so sc O L) :
    ∀ r ∈ fromWr s₀ sc O, Wr s₀ r := by
  intro r hr
  simp only [fromWr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rcases ha.hO with rfl | rfl; exacts [.inr (.inl rfl), .inr (.inr rfl)]
  · exact .inl ⟨sc, 2048, ha.hsc, rfl⟩

theorem FromArgs.rd {s₀ s : State} {so sc : Nat} {O : Addr} {L : Nat} (ha : FromArgs s₀ s so sc O L) :
    ∀ r ∈ fromRd s₀ so, ∃ o n, o + n ≤ 4704 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩ :=
  fun _ hr => ⟨so, 34, ha.hso, List.mem_singleton.mp hr⟩

/-- The sampler's precondition, its seed and its output, from its arguments. -/
theorem from_view {s₀ s : State} (hp : Pre s₀) (h : Env s₀ s) {so sc : Nat} {O : Addr} {L : Nat}
    (ha : FromArgs s₀ s so sc O L) :
    Sample.Pre (s.callEntry.withRegions (fromRd s₀ so) (fromWr s₀ sc O)) ∧
      Spec.Sha3.bytesAt (s.callEntry.withRegions (fromRd s₀ so) (fromWr s₀ sc O)).mem
        (Sample.S (s.callEntry.withRegions (fromRd s₀ so) (fromWr s₀ sc O)) + BitVec.ofNat 64 840) L =
        xof (Sample.B (s.callEntry.withRegions (fromRd s₀ so) (fromWr s₀ sc O))) L ∧
      Sample.B (s.callEntry.withRegions (fromRd s₀ so) (fromWr s₀ sc O)) =
        Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) 34 ∧
      Sample.A (s.callEntry.withRegions (fromRd s₀ so) (fromWr s₀ sc O)) = O := by
  have e : size = 4752 := rfl
  obtain ⟨hso, hsc, hsep, hO, g3, g4, g5, hbuf⟩ := ha
  have hOs : (polyRegion O).Disjoint ⟨S s₀, size⟩ := by rcases hO with rfl | rfl; exacts [hp.o0_s, hp.o1_s]
  have hOb : (STK s₀).Disjoint (polyRegion O) := by rcases hO with rfl | rfl; exacts [hp.b_o0, hp.b_o1]
  have hOf : O.toNat + 1024 ≤ 2 ^ 64 := by rcases hO with rfl | rfl; exacts [hp.fo0, hp.fo1]
  let V := s.callEntry.withRegions (fromRd s₀ so) (fromWr s₀ sc O)
  have eS : Sample.SEED V = S s₀ + BitVec.ofNat 64 so := (gpr_ce s _ _ (by decide : Reg.r3 ∉ linkRegs)).trans g3
  have eA : Sample.A V = O := (gpr_ce s _ _ (by decide : Reg.r4 ∉ linkRegs)).trans g4
  have eC : Sample.S V = S s₀ + BitVec.ofNat 64 sc := (gpr_ce s _ _ (by decide : Reg.r5 ∉ linkRegs)).trans g5
  have eb : Sample.STK V = STK s₀ := by
    simp only [V, Sample.STK, STK, State.withRegions_sp, State.callEntry_sp, h.sp]
  have eB : Sample.B V = Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) 34 := by
    show Spec.Sha3.bytesAt s.mem (Sample.SEED V) 34 = _
    rw [eS]
  have hpre : Sample.Pre V := by
    refine ⟨by simp only [V, State.withRegions_sp, State.callEntry_sp, h.sp]; exact hp.sp48,
      by simp only [V, eS, State.withRegions_rd], by simp only [V, eA, eC, State.withRegions_wr],
      by rw [eS, eA]; exact (hOs.sub_right (s_sub (by omega_using [hso, e]))).symm,
      by rw [eS, eC]; exact s_disj hp hsep (by omega_using [hso, e]) (by omega_using [hsc, e]),
      by rw [eA, eC]; exact hOs.sub_right (s_sub (by omega_using [hsc, e])),
      by rw [eb, eS]; exact hp.b_s.sub_right (s_sub (by omega_using [hso, e])),
      by rw [eb, eA]; exact hOb,
      by rw [eb, eC]; exact hp.b_s.sub_right (s_sub (by omega_using [hsc, e])),
      by rw [eS]; exact s_fit hp (by omega_using [hso, e]) (by decide),
      by rw [eA]; exact hOf,
      by rw [eC]; exact s_fit hp (by omega_using [hsc, e]) (by decide)⟩
  have hbuf' : Spec.Sha3.bytesAt V.mem (Sample.S V + BitVec.ofNat 64 840) L = xof (Sample.B V) L := by
    show Spec.Sha3.bytesAt s.mem _ L = _
    rw [eC, eB, Offset.add_add]; exact hbuf
  exact ⟨hpre, hbuf', eB, eA⟩

/-- The sampler `F` on the seed at `scratch + so`, into `O`, with the
working space at `scratch + sc` holding the XOF output. -/
theorem from_call (F : FromFn) {s₀ s : State} (hp : Pre s₀) (h : Env s₀ s) {so sc : Nat} {O : Addr}
    (ha : FromArgs s₀ s so sc O (168 * F.nb)) {Q : State → Prop}
    (hQ : ∀ s', Env s₀ s' →
      Frame [polyRegion O, ⟨S s₀ + BitVec.ofNat 64 sc, 2048⟩, STK s₀] s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      F.R (Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) 34) (s'.gpr .r3) →
      F.P (Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) 34) s'.mem O → Q s') :
    WP isa (.call F.name F.code) s Q := by
  obtain ⟨hpre, hbuf, eB, eA⟩ := from_view hp h ha
  have hk := F.view _ hpre hbuf
  refine call_ok hp h (k := F.k) F.k_ok F.depth hk ha.rd ha.wr fun s' he hf hcs hpost => ?_
  obtain ⟨h1, h2⟩ := F.post _ _ hk hpost
  rw [State.withRegions_gpr, eB] at h1
  rw [State.withRegions_mem, eA, eB] at h2
  exact hQ s' he hf hcs h1 h2

/-- `Env` through a block that writes no register of ours but `r29` and `r30`. -/
theorem Env.regs' {s₀ s t : State} (h : Env s₀ s) (m : t.mem = s.mem)
    (gp : ∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → t.gpr r = s.gpr r) (rd : t.rd = s.rd) (wr : t.wr = s.wr)
    (sp : t.sp = s.sp) : Env s₀ t :=
  ⟨(gp _ (by decide) (by decide) (by decide)).trans h.r27, (gp _ (by decide) (by decide) (by decide)).trans h.r28,
    (gp _ (by decide) (by decide) (by decide)).trans h.r31, rd.trans h.rd, wr.trans h.wr, sp.trans h.sp,
    fun r hr a b c d e => (gp r hr c d).trans (h.cs r hr a b c d e), m ▸ h.s27, m ▸ h.s28, m ▸ h.s29, m ▸ h.s30,
    m ▸ h.s31, m ▸ h.slr⟩

section
variable (F : FromFn)

/-- After both streams are sampled. -/
structure SDone (s₀ s : State) : Prop where
  env : Env s₀ s
  r29 : F.R (B s₀ 0) (s.gpr .r29)
  r3 : F.R (B s₀ 1) (s.gpr .r3)
  a0 : F.P (B s₀ 0) s.mem (O0 s₀)
  a1 : F.P (B s₀ 1) s.mem (O1 s₀)

theorem pres_r345 : ∀ r ∈ preserved, r ≠ .r3 ∧ r ≠ .r4 ∧ r ≠ .r5 := by decide

/-- Before the first stream's sampling. -/
def F1 (s₀ t : State) : Prop := XInv s₀ F.nb F.nb t ∧ FromArgs s₀ t 4624 0 (O0 s₀) (168 * F.nb)

/-- After the first stream's sampling. -/
structure F2 (s₀ t : State) : Prop where
  env : Env s₀ t
  r3 : F.R (B s₀ 0) (t.gpr .r3)
  a0 : F.P (B s₀ 0) t.mem (O0 s₀)
  seed1 : Spec.Sha3.bytesAt t.mem (S s₀ + BitVec.ofNat 64 4664) 34 = B s₀ 1
  out1 : Spec.Sha3.bytesAt t.mem (S s₀ + BitVec.ofNat 64 (2048 + 840)) (168 * F.nb) = xof (B s₀ 1) (168 * F.nb)

/-- Before the second stream's sampling. -/
structure F3 (s₀ t : State) : Prop where
  env : Env s₀ t
  r29 : F.R (B s₀ 0) (t.gpr .r29)
  a0 : F.P (B s₀ 0) t.mem (O0 s₀)
  args : FromArgs s₀ t 4664 2048 (O1 s₀) (168 * F.nb)
  seed1 : Spec.Sha3.bytesAt t.mem (S s₀ + BitVec.ofNat 64 4664) 34 = B s₀ 1

theorem s1_ok {s₀ s : State} (hp : Pre s₀) (hx : XInv s₀ F.nb F.nb s) :
    WP isa (.block [.addi .r3 .r31 oSeed0, mov .r4 .r27, mov .r5 .r31]) s (F1 F s₀) := by
  have h := hx.env
  have hk₁ : WP isa (.block [.addi .r3 .r31 oSeed0, mov .r4 .r27, mov .r5 .r31]) s fun s' => s'.mem = s.mem ∧
      s'.gpr .r3 = S s₀ + BitVec.ofNat 64 4624 ∧ s'.gpr .r4 = O0 s₀ ∧ s'.gpr .r5 = S s₀ ∧
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    prun [Pair.oSeed0, h.r31, h.r27]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl | pres_tac
  refine WP.mono hk₁ fun s₁ ⟨m₁, g3, g4, g5, gp, rd, wr, sp⟩ => ⟨⟨h.regs hp m₁ gp rd wr sp, m₁ ▸ hx.seed0,
    m₁ ▸ hx.seed1, fun k hk => m₁ ▸ hx.st k hk, (gp _ (by decide)).trans hx.r29, (gp _ (by decide)).trans hx.r30,
    fun k hk => m₁ ▸ hx.out k hk, hx.hh⟩, by decide, by decide, by decide, .inl rfl, g3, g4,
    by rw [g5]; exact (BitVec.add_zero _).symm, ?_⟩
  rw [m₁, hx.seed0]; exact hx.out 0 (by decide)

theorem c1_ok {s₀ s : State} (hp : Pre s₀) (h : F1 F s₀ s) : WP isa (.call F.name F.code) s (F2 F s₀) := by
  have e : size = 4752 := rfl
  have hnb := F.nb_le
  obtain ⟨hx, ha⟩ := h
  refine from_call F hp hx.env ha fun s₂ h₂ hf₂ _ f₂ p₂ => ?_
  rw [hx.seed0] at f₂ p₂
  have fr : ∀ {o n : Nat}, 2048 ≤ o → o + n ≤ 4752 →
      Spec.Sha3.bytesAt s₂.mem (S s₀ + BitVec.ofNat 64 o) n = Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 o) n :=
    fun {o n} h₁ h₂ => by
      refine VG.Proof.MlKem.bytesAt_frame hf₂ (fun r hr => ?_) (by omega_using [h₂])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hp.o0_s.sub_right (s_sub (by omega_using [h₂, e]))).symm
      · exact s_disj hp (.inr (by omega_using [h₁])) (by omega_using [h₂, e]) (by decide)
      · exact (hp.b_s.sub_right (s_sub (by omega_using [h₂, e]))).symm
  exact ⟨h₂, f₂, p₂, by rw [fr (by decide) (by decide)]; exact hx.seed1,
    by rw [fr (by decide) (by omega_using [hnb])]; exact hx.out 1 (by decide)⟩

theorem s2_ok {s₀ s : State} (h : F2 F s₀ s) :
    WP isa (.block [mov .r29 .r3, .addi .r3 .r31 oSeed1, mov .r4 .r28, .addi .r5 .r31 oScr1]) s (F3 F s₀) := by
  have e := h.env
  have hk₂ : WP isa (.block [mov .r29 .r3, .addi .r3 .r31 oSeed1, mov .r4 .r28, .addi .r5 .r31 oScr1]) s
      fun s' => s'.mem = s.mem ∧ s'.gpr .r29 = s.gpr .r3 ∧
      s'.gpr .r3 = S s₀ + BitVec.ofNat 64 4664 ∧ s'.gpr .r4 = O1 s₀ ∧ s'.gpr .r5 = S s₀ + BitVec.ofNat 64 2048 ∧
      (∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.sp = s.sp := by
    prun [Pair.oSeed1, Pair.oScr1, e.r31, e.r28]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl |
      (intro r hr a _; obtain ⟨b3, b4, b5⟩ := pres_r345 r hr; simp only [RegUpd.gpr_write_of_ne _ _ a,
        RegUpd.gpr_write_of_ne _ _ b3, RegUpd.gpr_write_of_ne _ _ b4, RegUpd.gpr_write_of_ne _ _ b5])
  refine WP.mono hk₂ fun s₃ ⟨m₃, g29, g3, g4, g5, gp, rd, wr, sp⟩ =>
    ⟨e.regs' m₃ gp rd wr sp, g29 ▸ h.r3, m₃ ▸ h.a0,
      ⟨by decide, by decide, by decide, .inr rfl, g3, g4, g5, ?_⟩, m₃ ▸ h.seed1⟩
  rw [m₃, h.seed1]; exact h.out1

theorem c2_ok {s₀ s : State} (hp : Pre s₀) (h : F3 F s₀ s) : WP isa (.call F.name F.code) s (SDone F s₀) := by
  refine from_call F hp h.env h.args fun s₄ h₄ hf₄ hcs₄ f₄ p₄ => ?_
  rw [h.seed1] at f₄ p₄
  refine ⟨h₄, by rw [hcs₄ _ (by decide)]; exact h.r29, f₄, ?_, p₄⟩
  refine F.P_frame hf₄ (fun r hr => ?_) h.a0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hp.o0_o1
  · exact hp.o0_s.sub_right (s_sub (by decide))
  · exact hp.b_o0.symm

theorem streams_ok {s₀ s : State} (hp : Pre s₀) (hx : XInv s₀ F.nb F.nb s) :
    WP isa (streamsOf (.call F.name F.code)) s (SDone F s₀) :=
  WP.seq (WP.mono (s1_ok F hp hx) fun _ h₁ => WP.seq (WP.mono (c1_ok F hp h₁) fun _ h₂ =>
    WP.seq (WP.mono (s2_ok F h₂) fun _ h₃ => c2_ok F hp h₃)))

/-! ## The end -/

/-- What the function leaves. -/
structure Done (s₀ s : State) : Prop where
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  r3 : F.R (B s₀ 0) (s.gpr .r3)
  r4 : F.R (B s₀ 1) (s.gpr .r4)
  a0 : F.P (B s₀ 0) s.mem (O0 s₀)
  a1 : F.P (B s₀ 1) s.mem (O1 s₀)

theorem finish_ok {s₀ s : State} (hp : Pre s₀) (h : SDone F s₀ s) : WP isa (.block finish) s (Done F s₀) := by
  have e := h.env
  have ld : ∀ o, 4704 ≤ o → o + 8 ≤ 4752 → InRegions (s.rd ++ s.wr) (S s₀ + BitVec.ofNat 64 o) 8 := fun o h₁ h₂ => by
    obtain ⟨r, hr, hc⟩ := s_in hp (o := o) (n := 8) h₂
    exact ⟨r, List.mem_append_right _ (by rw [e.wr]; exact hr), hc⟩
  have i0 := ld 4704 (by decide) (by decide)
  have i1 := ld 4712 (by decide) (by decide)
  have i2 := ld 4720 (by decide) (by decide)
  have i3 := ld 4728 (by decide) (by decide)
  have i4 := ld 4736 (by decide) (by decide)
  have i5 := ld 4744 (by decide) (by decide)
  have hk : WP isa (.block finish) s fun s' =>
      s'.gpr .r3 = s.gpr .r29 ∧ s'.gpr .r4 = s.gpr .r3 ∧ s'.lr = s₀.lr ∧ s'.gpr .r27 = s₀.gpr .r27 ∧
      s'.gpr .r28 = s₀.gpr .r28 ∧ s'.gpr .r29 = s₀.gpr .r29 ∧ s'.gpr .r30 = s₀.gpr .r30 ∧
      s'.gpr .r31 = s₀.gpr .r31 ∧
      (∀ r ∈ preserved, r ≠ .r27 → r ≠ .r28 → r ≠ .r29 → r ≠ .r30 → r ≠ .r31 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.sp = s.sp := by
    prun [finish, Pair.oSave, e.r31, i0, i1, i2, i3, i4, i5, e.s27, e.s28, e.s29, e.s30, e.s31, e.slr]
    refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, by trivial, by trivial, by trivial,
      fun r hr a b c d f => ?_, by trivial⟩
    have h0 : r ≠ .r0 := by rintro rfl; simp [preserved] at hr
    have h3 : r ≠ .r3 := by rintro rfl; simp [preserved] at hr
    have h4 : r ≠ .r4 := by rintro rfl; simp [preserved] at hr
    simp only [RegUpd.gpr_write, a, b, c, d, f, h0, h3, h4, ite_false]
  refine WP.mono hk fun s' ⟨r3, r4, lr, r27, r28, r29, r30, r31, cs, m, sp⟩ =>
    ⟨fun r hr => ?_, sp.trans e.sp, lr, r3 ▸ h.r29, r4 ▸ h.r3, m ▸ h.a0, m ▸ h.a1⟩
  by_cases a : r = .r27
  · subst a; exact r27
  by_cases b : r = .r28
  · subst b; exact r28
  by_cases c : r = .r29
  · subst c; exact r29
  by_cases d : r = .r30
  · subst d; exact r30
  by_cases f : r = .r31
  · subst f; exact r31
  exact (cs r hr a b c d f).trans (e.cs r hr a b c d f)

theorem correct {s₀ : State} (hp : Pre s₀) : WP isa (samplePairOf F.nb (.call F.name F.code)) s₀ (Done F s₀) :=
  WP.seq (WP.mono (enter_ok hp) fun _ h₁ =>
    WP.seq (WP.mono (xof_ok hp F.nb_pos F.nb_le h₁) fun _ h₂ =>
      WP.seq (WP.mono (streams_ok F hp h₂) fun _ h₃ => finish_ok F hp h₃)))

/-- The function's contract with the sampler `F`: what `F` says of each
seed, its results in `r3` and `r4`. -/
def kPairOf : Contract isa := mkK Pre
  (fun s₀ s => F.R (B s₀ 0) (s.gpr .r3) ∧ F.R (B s₀ 1) (s.gpr .r4) ∧ F.P (B s₀ 0) s.mem (O0 s₀) ∧
    F.P (B s₀ 1) s.mem (O1 s₀))
  (fun a b => regsEq [.r3, .r4, .r5, .r6] a b ∧ B a 0 = B b 0 ∧ B a 1 = B b 1)

theorem kPairOf_ok : ∀ s, (kPairOf F).pre s →
    ∃ t s', Exec isa (samplePairOf F.nb (.call F.name F.code)) s t s' ∧ abiPreserved s s' ∧ (kPairOf F).post s s' :=
  mkK_ok fun _ hp => WP.mono (correct F hp) fun _ h => ⟨h.pres, h.sp, h.lr, h.r3, h.r4, h.a0, h.a1⟩

end

/-- `vg_mlkem_sample_ntt_x2`'s contract: `SampleNTT` of each seed, bounded
by 280 iterations as `vg_mlkem_sample_ntt`'s, whether each finished in
`r3` and `r4`. -/
def kPair : Contract isa := mkK Pre
  (fun s₀ s => s.gpr .r3 = (if (sampleNTT 280 (B s₀ 0)).isSome then 1 else 0) ∧
    s.gpr .r4 = (if (sampleNTT 280 (B s₀ 1)).isSome then 1 else 0) ∧
    (∀ a, sampleNTT 280 (B s₀ 0) = some a → PolyIs s.mem (O0 s₀) a) ∧
    (∀ a, sampleNTT 280 (B s₀ 1) = some a → PolyIs s.mem (O1 s₀) a))
  (fun a b => regsEq [.r3, .r4, .r5, .r6] a b ∧ B a 0 = B b 0 ∧ B a 1 = B b 1)

theorem kPair_ok : ∀ s, kPair.pre s → ∃ t s', Exec isa samplePair s t s' ∧ abiPreserved s s' ∧ kPair.post s s' :=
  kPairOf_ok mlkemFrom

theorem pair_sdepth : sdepth samplePair ≤ 48 := by lit_decide

end VG.Proof.MlKem.PPC64LE.Pair
