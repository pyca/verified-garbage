module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Pair
public import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
public import VerifiedGarbage.Proof.MlKem.PPC64LE.HashTop
public import VerifiedGarbage.Proof.Sha3.Seed34
public import VerifiedGarbage.Proof.Sha3.Seed66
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
# ML-KEM on PPC64LE: the two-stream sampler, correctness

The phases of the function (`Impl/MlKem/PPC64LE/Pair.lean`), for streams of
either shape (`wd`: SHAKE128 or SHAKE256), each proved from the state the
previous one leaves: our caller's registers saved (`save_env`), what every
later phase keeps (`Env`); the lanes' first values into registers
(`setup_ok`); the seeds and the states stored, lane by lane (`stores_ok`,
for both), the seeds as `ρ ‖ idx` (`seed_bytes`) and the states as the
padded seeds (`st0_eq`); `nb` permutations of both states by
`vg_keccak_f1600_x2`, each followed by a block of each stream's output
(`xof_ok`, with the invariant `XInv`: the output so far is the stream's,
`out`); then the sampler on each stream (`FromFn`), and our caller's
registers restored. `vg_mlkem_sample_ntt_x2` is the function with SHAKE128,
three blocks and `vg_mlkem_sample_ntt_from` (`kPair`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Pair

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE VG.Impl.MlKem.PPC64LE.Pair
open VG.Spec.MlKem
open VG.Proof.MlKem.PPC64LE.Sample (gpr_write_pres readW_writeW_off gpr_ce)
open VG.Proof.Sha3 (byteOf iterF)
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-! ## The shape of the streams -/

theorem shape (wd : Bool) : (sw wd = 4 ∧ rl wd = 21) ∨ (sw wd = 8 ∧ rl wd = 17) := by cases wd <;> decide

/-- The layout, for `omega`. -/
theorem lay (wd : Bool) : seedLen wd = 8 * sw wd + 2 ∧ rate wd = 8 * rl wd ∧ oSeed1 wd = 4632 + 8 * sw wd ∧
    oSave wd = 4640 + 16 * sw wd ∧ size wd = 4688 + 16 * sw wd ∧
    ((sw wd = 4 ∧ rl wd = 21) ∨ (sw wd = 8 ∧ rl wd = 17)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, shape wd⟩

/-- The padded seed, before the first permutation. -/
def A0 (wd : Bool) (Bs : List Byte) : Spec.Sha3.State :=
  Proof.Sha3.xorByte (Proof.Sha3.xorByte (Proof.Sha3.Rep (rate wd) Bs) (seedLen wd) 0x1f) (rate wd - 1) 0x80

/-- The first `ℓ` bytes of the stream of the seed `Bs`: SHAKE256's
(`wd = true`) or SHAKE128's. -/
def out (wd : Bool) (Bs : List Byte) (ℓ : Nat) : List Byte :=
  Spec.Sha3.squeeze (rate wd) (VG.Proof.MlKem.padded (rate wd) Spec.Sha3.shakeSuffix Bs) ℓ

/-- Byte `p` of the stream. -/
def outByte (wd : Bool) (Bs : List Byte) (p : Nat) : Byte :=
  byteOf (iterF (p / rate wd) (VG.Proof.MlKem.padded (rate wd) Spec.Sha3.shakeSuffix Bs)) (p % rate wd)

theorem rate_pos (wd : Bool) : 0 < rate wd := by cases wd <;> decide
theorem rate_le (wd : Bool) : rate wd ≤ 200 := by cases wd <;> decide

theorem out_length (wd : Bool) (Bs : List Byte) (ℓ : Nat) : (out wd Bs ℓ).length = ℓ :=
  Proof.Sha3.length_squeeze (rate_pos wd) (rate_le wd) _ _

theorem out_getD (wd : Bool) (Bs : List Byte) {ℓ p : Nat} (hp : p < ℓ) : (out wd Bs ℓ).getD p 0 = outByte wd Bs p := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [out_length]; exact hp), Option.getD_some]
  exact Proof.Sha3.squeeze_getElem (rate_pos wd) (rate_le wd) _ hp

/-- SHAKE128's stream is ML-KEM's `XOF`. -/
theorem out_false (Bs : List Byte) (ℓ : Nat) : out false Bs ℓ = xof Bs ℓ := by
  rfl

theorem padded_A0 {wd : Bool} {Bs : List Byte} (h : Bs.length = seedLen wd) :
    VG.Proof.MlKem.padded (rate wd) Spec.Sha3.shakeSuffix Bs = Spec.Sha3.keccakF (A0 wd Bs) := by
  cases wd
  · exact Proof.Sha3.Seed34.padded_A0 h
  · exact Proof.Sha3.Seed66.padded_A0 h

theorem byteOf_A0 {wd : Bool} {Bs : List Byte} (h : Bs.length = seedLen wd) {q : Nat} (hq : q < 200) :
    byteOf (A0 wd Bs) q = if q < seedLen wd then Bs.getD q 0 else if q = seedLen wd then 0x1f
      else if q = rate wd - 1 then 0x80 else 0 := by
  cases wd
  · exact Proof.Sha3.Seed34.byteOf_A0 h hq
  · exact Proof.Sha3.Seed66.byteOf_A0 h hq

theorem outByte_A0 {wd : Bool} {Bs : List Byte} (h : Bs.length = seedLen wd) {n p : Nat} (hp : p < rate wd) :
    outByte wd Bs (rate wd * n + p) = byteOf (iterF (n + 1) (A0 wd Bs)) p := by
  cases wd
  · exact Proof.Sha3.Seed34.xofByte_A0 h hp
  · exact Proof.Sha3.Seed66.sByte_A0 h hp

section
variable (wd : Bool) (s₀ : State)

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
  Spec.Sha3.bytesAt s₀.mem (RHO s₀) (8 * sw wd) ++ [(idx s₀ k).setWidth 8, (idx s₀ k >>> 8).setWidth 8]

/-- Lane `l` of state `k` before the first permutation. -/
def laneW (k l : Nat) : BitVec 64 :=
  if l < sw wd then s₀.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * l)) 64
  else if l = sw wd then idx s₀ k ||| (0x1f : BitVec 16).setWidth 64 <<< 16
  else if l = rl wd - 1 then BitVec.ofNat 64 1 <<< 63 else BitVec.ofNat 64 0

end

structure Pre (wd : Bool) (s₀ : State) : Prop where
  sp48 : 48 ≤ s₀.sp.toNat
  rd : s₀.rd = [⟨RHO s₀, 8 * sw wd⟩]
  wr : s₀.wr = [polyRegion (O0 s₀), polyRegion (O1 s₀), ⟨S s₀, size wd⟩]
  rho_o0 : (⟨RHO s₀, 8 * sw wd⟩ : Region).Disjoint (polyRegion (O0 s₀))
  rho_o1 : (⟨RHO s₀, 8 * sw wd⟩ : Region).Disjoint (polyRegion (O1 s₀))
  rho_s : (⟨RHO s₀, 8 * sw wd⟩ : Region).Disjoint ⟨S s₀, size wd⟩
  o0_o1 : (polyRegion (O0 s₀)).Disjoint (polyRegion (O1 s₀))
  o0_s : (polyRegion (O0 s₀)).Disjoint ⟨S s₀, size wd⟩
  o1_s : (polyRegion (O1 s₀)).Disjoint ⟨S s₀, size wd⟩
  b_rho : (STK s₀).Disjoint ⟨RHO s₀, 8 * sw wd⟩
  b_o0 : (STK s₀).Disjoint (polyRegion (O0 s₀))
  b_o1 : (STK s₀).Disjoint (polyRegion (O1 s₀))
  b_s : (STK s₀).Disjoint ⟨S s₀, size wd⟩
  frho : (RHO s₀).toNat + 8 * sw wd ≤ 2 ^ 64
  fo0 : (O0 s₀).toNat + 1024 ≤ 2 ^ 64
  fo1 : (O1 s₀).toNat + 1024 ≤ 2 ^ 64
  fs : (S s₀).toNat + size wd ≤ 2 ^ 64
  i0 : (s₀.gpr .r7).toNat < 65536
  i1 : (s₀.gpr .r8).toNat < 65536

/-- What every phase after the first keeps: the pointers in `r27`, `r28`
and `r31`, our caller's registers and our return address in `scratch`. -/
structure Env (wd : Bool) (s₀ : State) (s : State) : Prop where
  r27 : s.gpr .r27 = O0 s₀
  r28 : s.gpr .r28 = O1 s₀
  r31 : s.gpr .r31 = S s₀
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  cs : ∀ r ∈ preserved, r ≠ .r27 → r ≠ .r28 → r ≠ .r29 → r ≠ .r30 → r ≠ .r31 → s.gpr r = s₀.gpr r
  s27 : s.mem.readW (S s₀ + BitVec.ofNat 64 (oSave wd)) 64 = s₀.gpr .r27
  s28 : s.mem.readW (S s₀ + BitVec.ofNat 64 (oSave wd + 8)) 64 = s₀.gpr .r28
  s29 : s.mem.readW (S s₀ + BitVec.ofNat 64 (oSave wd + 16)) 64 = s₀.gpr .r29
  s30 : s.mem.readW (S s₀ + BitVec.ofNat 64 (oSave wd + 24)) 64 = s₀.gpr .r30
  s31 : s.mem.readW (S s₀ + BitVec.ofNat 64 (oSave wd + 32)) 64 = s₀.gpr .r31
  slr : s.mem.readW (S s₀ + BitVec.ofNat 64 (oSave wd + 40)) 64 = s₀.lr

/-! ## Addresses -/

/-- A part of `scratch`. -/
theorem s_sub {wd : Bool} {s₀ : State} {o n : Nat} (h : o + n ≤ size wd) :
    Region.Sub ⟨S s₀ + BitVec.ofNat 64 o, n⟩ ⟨S s₀, size wd⟩ :=
  Offset.sub_base _ h

section
variable {wd : Bool} {s₀ : State} (hp : Pre wd s₀)
include hp

/-- Two parts of `scratch`, apart. -/
theorem s_disj {o₁ n₁ o₂ n₂ : Nat} (h : o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁)
    (h₁ : o₁ + n₁ ≤ size wd) (h₂ : o₂ + n₂ ≤ size wd) :
    Region.Disjoint ⟨S s₀ + BitVec.ofNat 64 o₁, n₁⟩ ⟨S s₀ + BitVec.ofNat 64 o₂, n₂⟩ := by
  have := hp.fs
  have L := lay wd
  exact Offset.disjoint _ h (by omega_using [h₁, L]) (by omega_using [h₂, L])

/-- A part of `scratch` is writable. -/
theorem s_in {o n : Nat} (h : o + n ≤ size wd) : InRegions s₀.wr (S s₀ + BitVec.ofNat 64 o) n :=
  ⟨⟨S s₀, size wd⟩, by rw [hp.wr]; simp,
    Offset.contains_base _ h (by have := hp.fs; have L := lay wd; omega_using [h, L])⟩

/-- A word of `ρ` is readable. -/
theorem rho_in {i : Nat} (h : i < sw wd) : InRegions (s₀.rd ++ s₀.wr) (RHO s₀ + BitVec.ofNat 64 (8 * i)) 8 :=
  ⟨⟨RHO s₀, 8 * sw wd⟩, by rw [hp.rd]; simp, Offset.contains_base _ (by omega_using [h])
    (by have := hp.frho; omega_using [h, shape wd])⟩

end

/-- A region a phase writes: a part of `scratch` below the saved registers,
or an output. -/
def Wr (wd : Bool) (s₀ : State) (r : Region) : Prop :=
  (∃ o n, o + n ≤ oSave wd ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩) ∨ r = polyRegion (O0 s₀) ∨ r = polyRegion (O1 s₀)

theorem Wr.save {wd : Bool} {s₀ : State} (hp : Pre wd s₀) {r : Region} (h : Wr wd s₀ r ∨ r = STK s₀) :
    (⟨S s₀ + BitVec.ofNat 64 (oSave wd), 48⟩ : Region).Disjoint r := by
  have L := lay wd
  rcases h with (⟨o, n, ho, rfl⟩ | rfl | rfl) | rfl
  · exact s_disj hp (by omega_using [ho]) (by omega_using [L]) (by omega_using [ho, L])
  · exact (hp.o0_s.sub_right (s_sub (by omega_using [L]))).symm
  · exact (hp.o1_s.sub_right (s_sub (by omega_using [L]))).symm
  · exact (hp.b_s.sub_right (s_sub (by omega_using [L]))).symm

/-- `Env` through writes of what the phases write, and of the stack. -/
theorem Env.frame {wd : Bool} {s₀ s s' : State} (hp : Pre wd s₀) (h : Env wd s₀ s) {rs : List Region}
    (hf : Frame rs s.mem s'.mem) (hrs : ∀ r ∈ rs, Wr wd s₀ r ∨ r = STK s₀)
    (gp : ∀ r ∈ preserved, s'.gpr r = s.gpr r) (rd : s'.rd = s.rd) (wr : s'.wr = s.wr) (sp : s'.sp = s.sp) :
    Env wd s₀ s' := by
  have L := lay wd
  have hsv : ∀ r ∈ rs, (⟨S s₀ + BitVec.ofNat 64 (oSave wd), 48⟩ : Region).Disjoint r :=
    fun r hr => Wr.save hp (hrs r hr)
  have k : ∀ d, oSave wd ≤ d → d + 8 ≤ oSave wd + 48 →
      s'.mem.readW (S s₀ + BitVec.ofNat 64 d) 64 = s.mem.readW (S s₀ + BitVec.ofNat 64 d) 64 :=
    fun d h₁ h₂ => hf.readW (Offset.contains _ h₁ (by omega_using [h₂]) (by omega_using [L])) hsv (by decide)
  exact ⟨(gp _ (by decide)).trans h.r27, (gp _ (by decide)).trans h.r28, (gp _ (by decide)).trans h.r31,
    rd.trans h.rd, wr.trans h.wr, sp.trans h.sp, fun r hr a b c d e => (gp r hr).trans (h.cs r hr a b c d e),
    (k _ (Nat.le_refl _) (by omega_using [])).trans h.s27, (k _ (by omega_using []) (by omega_using [])).trans h.s28,
    (k _ (by omega_using []) (by omega_using [])).trans h.s29, (k _ (by omega_using []) (by omega_using [])).trans h.s30,
    (k _ (by omega_using []) (by omega_using [])).trans h.s31, (k _ (by omega_using []) (by omega_using [])).trans h.slr⟩

/-- `Env` through a block that writes only registers other than ours. -/
theorem Env.regs {wd : Bool} {s₀ s t : State} (hp : Pre wd s₀) (h : Env wd s₀ s) (hm : t.mem = s.mem)
    (gp : ∀ r ∈ preserved, t.gpr r = s.gpr r) (rd : t.rd = s.rd) (wr : t.wr = s.wr) (sp : t.sp = s.sp) :
    Env wd s₀ t :=
  h.frame hp (rs := []) (by rw [hm]; exact Frame.refl _ _) (fun _ hr => absurd hr List.not_mem_nil) gp rd wr sp

/-- `Env` through a block that writes no register of ours but `r29` and `r30`. -/
theorem Env.regs' {wd : Bool} {s₀ s t : State} (h : Env wd s₀ s) (m : t.mem = s.mem)
    (gp : ∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → t.gpr r = s.gpr r) (rd : t.rd = s.rd) (wr : t.wr = s.wr)
    (sp : t.sp = s.sp) : Env wd s₀ t :=
  ⟨(gp _ (by decide) (by decide) (by decide)).trans h.r27, (gp _ (by decide) (by decide) (by decide)).trans h.r28,
    (gp _ (by decide) (by decide) (by decide)).trans h.r31, rd.trans h.rd, wr.trans h.wr, sp.trans h.sp,
    fun r hr a b c d e => (gp r hr c d).trans (h.cs r hr a b c d e), m ▸ h.s27, m ▸ h.s28, m ▸ h.s29, m ▸ h.s30,
    m ▸ h.s31, m ▸ h.slr⟩

/-! ## Saving our caller's registers -/

/-- The offsets of the saved registers, for the stores and loads. -/
theorem save_offs (wd : Bool) : ∀ c ∈ [8, 16, 24, 32, 40], (oSave wd + c) % 8 = 0 ∧ oSave wd + c < 32768 := by
  cases wd <;> decide

theorem save_ok {wd : Bool} {s₀ : State} (hp : Pre wd s₀) :
    WP isa (.block (save wd)) s₀ fun s =>
        (∀ r ∈ preserved, r ≠ .r27 → r ≠ .r28 → r ≠ .r31 → s.gpr r = s₀.gpr r) ∧
        s.gpr .r27 = O0 s₀ ∧ s.gpr .r28 = O1 s₀ ∧ s.gpr .r31 = S s₀ ∧ s.gpr .r3 = RHO s₀ ∧
        s.gpr .r7 = s₀.gpr .r7 ∧ s.gpr .r8 = s₀.gpr .r8 ∧
        s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧
        s.mem = (((((s₀.mem.writeW (S s₀ + BitVec.ofNat 64 (oSave wd)) (s₀.gpr .r27)).writeW
          (S s₀ + BitVec.ofNat 64 (oSave wd + 8)) (s₀.gpr .r28)).writeW (S s₀ + BitVec.ofNat 64 (oSave wd + 16))
          (s₀.gpr .r29)).writeW (S s₀ + BitVec.ofNat 64 (oSave wd + 24)) (s₀.gpr .r30)).writeW
          (S s₀ + BitVec.ofNat 64 (oSave wd + 32)) (s₀.gpr .r31)).writeW
          (S s₀ + BitVec.ofNat 64 (oSave wd + 40)) s₀.lr := by
  have L := lay wd
  have w1 := s_in hp (o := oSave wd) (n := 8) (by omega_using [L])
  have w2 := s_in hp (o := oSave wd + 8) (n := 8) (by omega_using [L])
  have w3 := s_in hp (o := oSave wd + 16) (n := 8) (by omega_using [L])
  have w4 := s_in hp (o := oSave wd + 24) (n := 8) (by omega_using [L])
  have w5 := s_in hp (o := oSave wd + 32) (n := 8) (by omega_using [L])
  have w6 := s_in hp (o := oSave wd + 40) (n := 8) (by omega_using [L])
  have a1 : oSave wd % 8 = 0 ∧ oSave wd < 32768 := by cases wd <;> decide
  have a2 := save_offs wd 8 (by simp)
  have a3 := save_offs wd 16 (by simp)
  have a4 := save_offs wd 24 (by simp)
  have a5 := save_offs wd 32 (by simp)
  have a6 := save_offs wd 40 (by simp)
  prun [save, saved, List.map_cons, List.map_nil, List.cons_append, List.nil_append, w1, w2, w3, w4, w5, w6,
    a1, a2, a3, a4, a5, a6]
  refine ⟨fun r hr a b c => ?_, by repeat' constructor⟩
  have h0 : r ≠ .r0 := by rintro rfl; simp [preserved] at hr
  simp only [RegUpd.gpr_write, a, b, c, h0, ite_false]

/-- The registers saved: `Env` holds, and memory changed only where they are. -/
theorem save_env {wd : Bool} {s₀ : State} (hp : Pre wd s₀) : WP isa (.block (save wd)) s₀ fun s =>
    Env wd s₀ s ∧ Frame [⟨S s₀ + BitVec.ofNat 64 (oSave wd), 48⟩] s₀.mem s.mem ∧ s.gpr .r3 = RHO s₀ ∧
      s.gpr .r7 = s₀.gpr .r7 ∧ s.gpr .r8 = s₀.gpr .r8 := by
  have fs := hp.fs
  have L := lay wd
  refine WP.mono (save_ok hp) fun s ⟨gcs, g27, g28, g31, g3, g7, g8, rd, wr, sp, m⟩ => ?_
  have fr : Frame [⟨S s₀ + BitVec.ofNat 64 (oSave wd), 48⟩] s₀.mem s.mem := by
    rw [m]
    refine (((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
      (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_
      |>.writeW (List.mem_singleton_self _) _ ?_ <;>
      exact Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [L])
  refine ⟨⟨g27, g28, g31, rd, wr, sp, fun r hr a b _ _ c => gcs r hr a b c, ?_, ?_, ?_, ?_, ?_, ?_⟩, fr, g3, g7, g8⟩ <;>
  · rw [m]
    simp (disch := omega_using [L]) only [readW_writeW_off, Mem.readW_writeW_self64]

/-! ## The lanes' first values -/

theorem i8 {i : Nat} (hi : i < 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  omega_using [hi]

/-- The index's two bytes, in the first two of its lane. -/
theorem lane4_lo (x : BitVec 64) : (x ||| (0x1f : BitVec 16).setWidth 64 <<< 16).extractLsb' 0 8 = x.setWidth 8 ∧
    (x ||| (0x1f : BitVec 16).setWidth 64 <<< 16).extractLsb' 8 8 = (x >>> 8).setWidth 8 := by
  constructor <;> ext i hi <;> rcases i8 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

/-- The suffix, and zeros, in the rest of the index's lane. -/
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

theorem B_length (wd : Bool) (s₀ : State) (k : Nat) : (B wd s₀ k).length = seedLen wd := by
  rw [B, List.length_append, VG.Proof.MlKem.bytesAt_length]; rfl

theorem B_get (wd : Bool) (s₀ : State) (k : Nat) {j : Nat} (hj : j < seedLen wd) :
    (B wd s₀ k).getD j 0 = if j < 8 * sw wd then s₀.mem (RHO s₀ + BitVec.ofNat 64 j)
      else if j = 8 * sw wd then (idx s₀ k).setWidth 8 else (idx s₀ k >>> 8).setWidth 8 := by
  have L := lay wd
  unfold B
  by_cases h32 : j < 8 * sw wd
  · rw [ite_eq_left h32, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by rw [VG.Proof.MlKem.bytesAt_length]; exact h32)]
    exact VG.Proof.MlKem.bytesAt_getD _ _ h32
  · rw [ite_eq_right h32, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [VG.Proof.MlKem.bytesAt_length]; omega_using [h32]),
      VG.Proof.MlKem.bytesAt_length]
    rcases (show j = 8 * sw wd ∨ j = 8 * sw wd + 1 by omega_using [hj, h32, L]) with rfl | rfl
    · simp
    · simp

/-- Byte `j` of the seed's doublewords in the lanes is `ρ`'s. -/
theorem laneW_rho (wd : Bool) (s₀ : State) (k : Nat) {j : Nat} (hj : j < 8 * sw wd) :
    (laneW wd s₀ k (j / 8)).extractLsb' (8 * (j % 8)) 8 = s₀.mem (RHO s₀ + BitVec.ofNat 64 j) := by
  rw [laneW, ite_eq_left (by omega_using [hj] : j / 8 < sw wd)]
  exact (bytes_of_words (W := fun l => s₀.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * l)) 64) (n := sw wd)
    (fun _ _ => rfl) hj).symm

/-- The seed, from the first `sw + 1` lanes stored at `q`. -/
theorem seed_bytes {wd : Bool} {s₀ : State} {k : Nat} {m : Mem} {q : Addr}
    (h : ∀ l < sw wd + 1, m.readW (q + BitVec.ofNat 64 (8 * l)) 64 = laneW wd s₀ k l) :
    Spec.Sha3.bytesAt m q (seedLen wd) = B wd s₀ k := by
  have L := lay wd
  refine VG.Proof.MlKem.bytesAt_eq (B_length wd s₀ k) fun j hj => ?_
  have eg : (B wd s₀ k)[j]'(by rw [B_length]; exact hj) = (B wd s₀ k).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
  rw [bytes_of_words h (by omega_using [hj, L]), eg, B_get wd s₀ k hj]
  by_cases h32 : j < 8 * sw wd
  · rw [ite_eq_left h32, laneW_rho wd s₀ k h32]
  · rw [ite_eq_right h32, laneW, ite_eq_right (by omega_using [h32] : ¬ j / 8 < sw wd),
      ite_eq_left (by omega_using [hj, h32, L] : j / 8 = sw wd)]
    rcases (show j = 8 * sw wd ∨ j = 8 * sw wd + 1 by omega_using [hj, h32, L]) with rfl | rfl
    · rw [ite_eq_left rfl, show 8 * sw wd % 8 = 0 by omega_using []]; exact (lane4_lo _).1
    · rw [ite_eq_right (by omega_using []), show (8 * sw wd + 1) % 8 = 1 by omega_using []]; exact (lane4_lo _).2

/-- The states before the first permutation: the padded seeds. -/
theorem st0_eq {wd : Bool} {s₀ : State} {k : Nat} (hi : (idx s₀ k).toNat < 65536) :
    (Vector.ofFn fun i : Fin 25 => laneW wd s₀ k i.val) = A0 wd (B wd s₀ k) := by
  have L := lay wd
  apply Proof.Sha3.ext_bytes
  intro j hj
  rw [byteOf_A0 (B_length wd s₀ k) hj]
  have e : byteOf (Vector.ofFn fun i : Fin 25 => laneW wd s₀ k i.val) j =
      (laneW wd s₀ k (j / 8)).extractLsb' (8 * (j % 8)) 8 := by
    simp only [byteOf, getElem!_pos (Vector.ofFn fun i : Fin 25 => laneW wd s₀ k i.val) (j / 8)
      (by omega_using [hj]), Vector.getElem_ofFn]
  rw [e]
  by_cases h32 : j < 8 * sw wd
  · rw [ite_eq_left (by omega_using [h32, L] : j < seedLen wd), B_get wd s₀ k (by omega_using [h32, L]),
      ite_eq_left h32, laneW_rho wd s₀ k h32]
  · rw [laneW, ite_eq_right (by omega_using [h32] : ¬ j / 8 < sw wd)]
    by_cases h40 : j < 8 * sw wd + 8
    · rw [ite_eq_left (by omega_using [h32, h40] : j / 8 = sw wd)]
      rcases (show j = 8 * sw wd ∨ j = 8 * sw wd + 1 ∨ 8 * sw wd + 2 ≤ j by omega_using [h32]) with rfl | rfl | h
      · rw [ite_eq_left (by omega_using [L] : 8 * sw wd < seedLen wd), B_get wd s₀ k (by omega_using [L]),
          ite_eq_right (by omega_using []), ite_eq_left rfl, show 8 * sw wd % 8 = 0 by omega_using []]
        exact (lane4_lo _).1
      · rw [ite_eq_left (by omega_using [L] : 8 * sw wd + 1 < seedLen wd), B_get wd s₀ k (by omega_using [L]),
          ite_eq_right (by omega_using []), ite_eq_right (by omega_using []),
          show (8 * sw wd + 1) % 8 = 1 by omega_using []]
        exact (lane4_lo _).2
      · rw [lane4_hi _ hi (by omega_using [h, h40]) (Nat.mod_lt _ (by decide)),
          ite_eq_right (by omega_using [h, L] : ¬ j < seedLen wd)]
        by_cases e34 : j = seedLen wd
        · rw [ite_eq_left (by omega_using [e34, L] : j % 8 = 2), ite_eq_left e34]
        · rw [ite_eq_right (by omega_using [e34, h, h40, L] : ¬ j % 8 = 2), ite_eq_right e34,
            ite_eq_right (by omega_using [h40, L] : ¬ j = rate wd - 1)]
    · rw [ite_eq_right (by omega_using [h40] : ¬ j / 8 = sw wd), ite_eq_right (by omega_using [h40, L] : ¬ j < seedLen wd),
        ite_eq_right (by omega_using [h40, L] : ¬ j = seedLen wd)]
      by_cases h20 : j / 8 = rl wd - 1
      · rw [ite_eq_left h20, pad_byte _ (Nat.mod_lt _ (by decide))]
        by_cases e : j = rate wd - 1
        · rw [ite_eq_left (by omega_using [e, L] : j % 8 = 7), ite_eq_left e]
        · rw [ite_eq_right (by omega_using [e, h20, L] : ¬ j % 8 = 7), ite_eq_right e]
      · rw [ite_eq_right h20, ite_eq_right (by omega_using [h20, L] : ¬ j = rate wd - 1)]
        exact BitVec.extractLsb'_zero ..

/-! ## The setup -/

/-- The registers hold the lanes' first values. -/
def Lanes (wd : Bool) (s₀ s : State) : Prop := ∀ k < 2, ∀ l < 25, s.gpr (laneReg wd k l) = laneW wd s₀ k l

/-- After the first `i` loads of the seed's doublewords. -/
structure LInv (s₀ s : State) (i : Nat) (t : State) : Prop where
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  lr : t.lr = s.lr
  val : ∀ j < i, t.gpr (w j) = s.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * j)) 64
  other : ∀ r, (∀ j < i, r ≠ w j) → t.gpr r = s.gpr r

theorem w_facts : ∀ j < 8, w j ≠ .r3 ∧ w j ≠ .r5 ∧ w j ≠ .r6 ∧ w j ≠ .r7 ∧ w j ≠ .r8 ∧
    ∀ i < j, w i ≠ w j := by decide

theorem w_pres : ∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → ∀ j < 8, r ≠ w j := by decide

theorem loads_ok {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (g3 : s.gpr .r3 = RHO s₀) (hrd : s.rd = s₀.rd)
    (hwr : s.wr = s₀.wr) :
    WP isa (.block ((List.range (sw wd)).map fun i => .load .d (w i) .r3 (8 * i))) s (LInv s₀ s (sw wd)) := by
  have L := lay wd
  rw [List.map_eq_flatMap]
  refine wp_range_flatMap (M := isa) (LInv s₀ s) (fun l t hl h => ?_) (sw wd) (Nat.le_refl _) s
    ⟨rfl, rfl, rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl⟩
  obtain ⟨n3, -, -, -, -, ninj⟩ := w_facts l (by omega_using [hl, L])
  have t3 : t.gpr .r3 = RHO s₀ := (h.other _ fun j hj => (w_facts j (by omega_using [hj, hl, L])).1.symm).trans g3
  have hin : InRegions (t.rd ++ t.wr) (t.gpr .r3 + BitVec.ofNat 64 (8 * l)) 8 := by
    rw [t3, h.rd, h.wr, hrd, hwr]; exact rho_in hp hl
  apply WP.of_runBlock
  rw [runBlock_cons, exec_ld ⟨by omega_using [], by omega_using [hl, L]⟩ hin, runStep_some, runBlock_nil]
  refine ⟨_, rfl, h.mem, h.rd, h.wr, h.sp, h.lr, fun j hj => ?_, fun r hr => ?_⟩
  · by_cases ej : j = l
    · subst ej; rw [RegUpd.gpr_write_self, t3, h.mem]
    · rw [RegUpd.gpr_write_of_ne _ _ (ninj j (by omega_using [hj, ej]))]
      exact h.val j (by omega_using [hj, ej])
  · rw [RegUpd.gpr_write_of_ne _ _ (hr l (Nat.lt_succ_self _))]
    exact h.other r fun j hj => hr j (by omega_using [hj])

theorem setup_ok {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (h : Env wd s₀ s) (g3 : s.gpr .r3 = RHO s₀)
    (g7 : s.gpr .r7 = s₀.gpr .r7) (g8 : s.gpr .r8 = s₀.gpr .r8)
    (hrho : ∀ i < sw wd, s.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * i)) 64 =
      s₀.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * i)) 64) :
    WP isa (.block (setup wd)) s fun s' => Env wd s₀ s' ∧ s'.mem = s.mem ∧ Lanes wd s₀ s' := by
  have L := lay wd
  rw [setup, WP.block_append_iff]
  refine WP.mono (loads_ok hp g3 h.rd h.wr) fun s₁ h₁ => ?_
  have n78 : ∀ j < sw wd, Reg.r7 ≠ w j ∧ Reg.r8 ≠ w j := fun j hj =>
    ⟨(w_facts j (by omega_using [hj, L])).2.2.2.1.symm, (w_facts j (by omega_using [hj, L])).2.2.2.2.1.symm⟩
  have g7₁ : s₁.gpr .r7 = s₀.gpr .r7 := (h₁.other _ fun j hj => (n78 j hj).1).trans g7
  have g8₁ : s₁.gpr .r8 = s₀.gpr .r8 := (h₁.other _ fun j hj => (n78 j hj).2).trans g8
  have hk : WP isa (.block ([.oris .r7 .r7 0x1f, .oris .r8 .r8 0x1f, .li .r5 0, .li .r6 1, .lsl .r6 .r6 63] :
      List Instr)) s₁ fun s' =>
      s'.gpr .r7 = s₀.gpr .r7 ||| (0x1f : BitVec 16).setWidth 64 <<< 16 ∧
      s'.gpr .r8 = s₀.gpr .r8 ||| (0x1f : BitVec 16).setWidth 64 <<< 16 ∧
      s'.gpr .r5 = BitVec.ofNat 64 0 ∧ s'.gpr .r6 = BitVec.ofNat 64 1 <<< 63 ∧
      (∀ r, r ≠ .r5 → r ≠ .r6 → r ≠ .r7 → r ≠ .r8 → s'.gpr r = s₁.gpr r) ∧
      s'.mem = s₁.mem ∧ s'.rd = s₁.rd ∧ s'.wr = s₁.wr ∧ s'.sp = s₁.sp := by
    prun [exec_oris, g7₁, g8₁]
    and_intros <;> first | exact trivial | rfl |
      (intro r a b c d; simp only [RegUpd.gpr_write_of_ne _ _ a, RegUpd.gpr_write_of_ne _ _ b,
        RegUpd.gpr_write_of_ne _ _ c, RegUpd.gpr_write_of_ne _ _ d])
  refine WP.mono hk fun s' ⟨g7', g8', g5, g6, go, m, rd, wr, sp⟩ => ⟨?_, m.trans h₁.mem, fun k hk l hl => ?_⟩
  · refine h.regs' (m.trans h₁.mem) (fun r hr a b => ?_) (rd.trans h₁.rd) (wr.trans h₁.wr) (sp.trans h₁.sp)
    have hn : r ≠ .r5 ∧ r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r8 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp [preserved] at hr)
    rw [go r hn.1 hn.2.1 hn.2.2.1 hn.2.2.2]
    exact h₁.other r fun j hj => w_pres r hr a b j (by omega_using [hj, L])
  unfold laneReg laneW
  by_cases h4 : l < sw wd
  · rw [ite_eq_left h4, ite_eq_left h4, ← hrho l h4, ← h₁.val l h4]
    obtain ⟨-, n5, n6, n7, n8, -⟩ := w_facts l (by omega_using [h4, L])
    exact go _ n5 n6 n7 n8
  · rw [ite_eq_right h4, ite_eq_right h4]
    by_cases e4 : l = sw wd
    · rw [ite_eq_left e4, ite_eq_left e4, idx]
      rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
      · exact g7'
      · exact g8'
    · rw [ite_eq_right e4, ite_eq_right e4]
      by_cases e20 : l = rl wd - 1
      · rw [ite_eq_left e20, ite_eq_left e20]; exact g6
      · rw [ite_eq_right e20, ite_eq_right e20]; exact g5

/-! ## Stores of both states' lanes -/

/-- After the first `i` lanes of a block storing lane `l` of the two states
at `a l` and `b l` in `scratch`, within `len` bytes from `base`. -/
structure PInv (wd : Bool) (s₀ s₁ : State) (a b : Nat → Nat) (base len : Nat) (i : Nat) (s : State) : Prop where
  gpr : s.gpr = s₁.gpr
  lr : s.lr = s₁.lr
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  sp : s.sp = s₁.sp
  frame : Frame [⟨S s₀ + BitVec.ofNat 64 base, len⟩] s₁.mem s.mem
  val : ∀ l < i, s.mem.readW (S s₀ + BitVec.ofNat 64 (a l)) 64 = laneW wd s₀ 0 l ∧
    s.mem.readW (S s₀ + BitVec.ofNat 64 (b l)) 64 = laneW wd s₀ 1 l

theorem stores_ok {wd : Bool} {s₀ s₁ : State} (hp : Pre wd s₀) {a b : Nat → Nat} {base len N : Nat}
    (g31 : s₁.gpr .r31 = S s₀) (hwr : s₁.wr = s₀.wr) (hl : Lanes wd s₀ s₁) (hN : N ≤ 25)
    (ho : ∀ l < N, a l % 8 = 0 ∧ b l % 8 = 0 ∧ base ≤ a l ∧ a l + 8 ≤ base + len ∧ base ≤ b l ∧
      b l + 8 ≤ base + len)
    (hbl : base + len ≤ size wd)
    (hsep : ∀ l < N, ∀ j < N, (a j + 8 ≤ b l ∨ b l + 8 ≤ a j) ∧
      (j < l → (a j + 8 ≤ a l ∨ a l + 8 ≤ a j) ∧ (b j + 8 ≤ a l ∨ a l + 8 ≤ b j) ∧
        (b j + 8 ≤ b l ∨ b l + 8 ≤ b j))) :
    WP isa (.block ((List.range N).flatMap fun l =>
      [.store .d (laneReg wd 0 l) .r31 (a l), .store .d (laneReg wd 1 l) .r31 (b l)])) s₁
      (PInv wd s₀ s₁ a b base len N) := by
  have L := lay wd
  refine wp_range_flatMap (M := isa) (PInv wd s₀ s₁ a b base len) (fun l s hlN h => ?_) N (Nat.le_refl _) s₁
    ⟨rfl, rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  obtain ⟨oa, ob, ba, ea, bb, eb⟩ := ho l hlN
  have fs := hp.fs
  have ha : a l % 8 = 0 ∧ a l < 32768 := ⟨oa, by omega_using [ea, hbl, L]⟩
  have hb : b l % 8 = 0 ∧ b l < 32768 := ⟨ob, by omega_using [eb, hbl, L]⟩
  have ia : InRegions s.wr (S s₀ + BitVec.ofNat 64 (a l)) 8 := by
    rw [h.wr, hwr]; exact s_in hp (by omega_using [ea, hbl])
  have ib : InRegions s.wr (S s₀ + BitVec.ofNat 64 (b l)) 8 := by
    rw [h.wr, hwr]; exact s_in hp (by omega_using [eb, hbl])
  have v0 := hl 0 (by decide) l (by omega_using [hlN, hN])
  have v1 := hl 1 (by decide) l (by omega_using [hlN, hN])
  apply WP.of_runBlock
  rw [runBlock_cons, exec_std ha (by rw [h.gpr, g31]; exact ia), runStep_some, runBlock_cons,
    exec_std hb (by show InRegions s.wr _ 8; rw [h.gpr, g31]; exact ib), runStep_some, runBlock_nil]
  refine ⟨_, rfl, h.gpr, h.lr, h.rd, h.wr, h.sp, ?_, fun j hj => ?_⟩
  · simp only [h.gpr, g31]
    exact (h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains _ ba ea (by omega_using [hbl, L]))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ bb eb (by omega_using [hbl, L]))
  · simp only [h.gpr, g31, v0, v1]
    obtain ⟨s1, s2⟩ := hsep l hlN j (by omega_using [hj, hlN])
    by_cases ej : j = l
    · subst ej
      rw [readW_writeW_off _ _ _ s1 (by omega_using [ea, hbl, L]) (by omega_using [eb, hbl, L]),
        Mem.readW_writeW_self64, Mem.readW_writeW_self64]
      exact ⟨rfl, rfl⟩
    · obtain ⟨t1, t2, t3⟩ := s2 (by omega_using [hj, ej])
      obtain ⟨_, _, _, ea', _, eb'⟩ := ho j (by omega_using [hj, hlN])
      rw [readW_writeW_off _ _ _ s1 (by omega_using [ea', hbl, L]) (by omega_using [eb, hbl, L]),
        readW_writeW_off _ _ _ t1 (by omega_using [ea', hbl, L]) (by omega_using [ea, hbl, L]),
        readW_writeW_off _ _ _ t3 (by omega_using [eb', hbl, L]) (by omega_using [eb, hbl, L]),
        readW_writeW_off _ _ _ t2 (by omega_using [eb', hbl, L]) (by omega_using [ea, hbl, L])]
      exact h.val j (by omega_using [hj, ej])

/-! ## Entering: the seeds and the states -/

theorem stateX2_of {wd : Bool} {m : Mem} {s₀ : State} {k : Nat}
    (h : ∀ l < 25, m.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l + 8 * k)) 64 = laneW wd s₀ k l) :
    Proof.Sha3.stateX2At m (S s₀ + BitVec.ofNat 64 4096) k = Vector.ofFn fun i : Fin 25 => laneW wd s₀ k i.val := by
  apply Vector.ext
  intro i hi
  simp only [Proof.Sha3.stateX2At, Vector.getElem_ofFn]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4096 + 8 * (2 * i + k) = 4096 + 16 * i + 8 * k by omega_using []]
  exact h i hi

theorem seed_of {wd : Bool} {m : Mem} {s₀ : State} {k o : Nat}
    (h : ∀ l < sw wd + 1, m.readW (S s₀ + BitVec.ofNat 64 (o + 8 * l)) 64 = laneW wd s₀ k l) :
    Spec.Sha3.bytesAt m (S s₀ + BitVec.ofNat 64 o) (seedLen wd) = B wd s₀ k :=
  seed_bytes fun l hl => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h l hl

/-- What the function's first block leaves. -/
structure Entered (wd : Bool) (s₀ s : State) : Prop where
  env : Env wd s₀ s
  seed0 : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 4624) (seedLen wd) = B wd s₀ 0
  seed1 : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 (oSeed1 wd)) (seedLen wd) = B wd s₀ 1
  st : ∀ k < 2, Proof.Sha3.stateX2At s.mem (S s₀ + BitVec.ofNat 64 4096) k = A0 wd (B wd s₀ k)

theorem enter_ok {wd : Bool} {s₀ : State} (hp : Pre wd s₀) :
    WP isa (.block (save wd ++ (setup wd ++ (seeds wd ++ states wd)))) s₀ (Entered wd s₀) := by
  have fs := hp.fs
  have L := lay wd
  rw [WP.block_append_iff]
  refine WP.mono (save_env hp) fun s₁ ⟨e₁, fr, g3, g7, g8⟩ => ?_
  rw [WP.block_append_iff]
  have hrho : ∀ i < sw wd, s₁.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * i)) 64 =
      s₀.mem.readW (RHO s₀ + BitVec.ofNat 64 (8 * i)) 64 := fun i hi =>
    fr.readW (Offset.contains_base (RHO s₀) (d := 8 * i) (n := 8) (k := 8 * sw wd) (by omega_using [hi])
        (by have := hp.frho; omega_using [hi, L]))
      (fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact hp.rho_s.sub_right (s_sub (by omega_using [L]))) (by decide)
  refine WP.mono (setup_ok hp e₁ g3 g7 g8 hrho) fun s₂ ⟨e₂, _, hl₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (stores_ok (a := fun l => 4624 + 8 * l) (b := fun l => oSeed1 wd + 8 * l) (base := 4624)
    (len := 16 * (sw wd + 1)) (N := sw wd + 1)
    hp e₂.r31 e₂.wr hl₂ (by omega_using [L]) (fun l hl => by omega_using [hl, L]) (by omega_using [L])
    (fun l hl j hj => ⟨by omega_using [hl, hj, L], fun h => ⟨by omega_using [h], by omega_using [hl, hj, L],
      by omega_using [h]⟩⟩))
    fun s₃ h₃ => ?_
  have e₃ : Env wd s₀ s₃ := e₂.frame hp h₃.frame (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact .inl (.inl ⟨4624, _, by omega_using [L], rfl⟩))
    (fun r _ => by rw [h₃.gpr]) h₃.rd h₃.wr h₃.sp
  have hl₃ : Lanes wd s₀ s₃ := fun k hk l hl => by rw [h₃.gpr]; exact hl₂ k hk l hl
  refine WP.mono (stores_ok (a := fun l => 4096 + 16 * l) (b := fun l => 4096 + 16 * l + 8) (base := 4096) (len := 400)
    (N := 25) hp (by rw [h₃.gpr]; exact e₂.r31) (by rw [h₃.wr]; exact e₂.wr) hl₃ (Nat.le_refl _)
    (fun l hl => by omega_using [hl]) (by omega_using [L])
    (fun l hl j hj => ⟨by omega_using [hl, hj], fun h => ⟨by omega_using [h], by omega_using [h], by omega_using [h]⟩⟩))
    fun s₄ h₄ => ?_
  have fr₄ : Frame [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩] s₃.mem s₄.mem := h₄.frame
  have sd : ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 4096, 400⟩ : Region)],
      Region.Disjoint ⟨S s₀ + BitVec.ofNat 64 4624, 8 * (sw wd + 1)⟩ r ∧
      Region.Disjoint ⟨S s₀ + BitVec.ofNat 64 (oSeed1 wd), 8 * (sw wd + 1)⟩ r := fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨s_disj hp (by omega_using []) (by omega_using [L]) (by omega_using [L]),
      s_disj hp (by omega_using [L]) (by omega_using [L]) (by omega_using [L])⟩
  have keep : ∀ o, (o = 4624 ∨ o = oSeed1 wd) → ∀ l < sw wd + 1,
      s₄.mem.readW (S s₀ + BitVec.ofNat 64 (o + 8 * l)) 64 = s₃.mem.readW (S s₀ + BitVec.ofNat 64 (o + 8 * l)) 64 :=
    fun o ho l hl => fr₄.readW (Offset.contains (S s₀) (e := o) (k := 8 * (sw wd + 1)) (d := o + 8 * l) (n := 8)
      (by omega_using []) (by omega_using [hl]) (by rcases ho with rfl | rfl <;> omega_using [L]))
      (fun r hr => by rcases ho with rfl | rfl; exacts [(sd r hr).1, (sd r hr).2]) (by decide)
  refine ⟨e₃.frame hp fr₄ (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact .inl (.inl ⟨4096, 400, by omega_using [L], rfl⟩))
      (fun r _ => by rw [h₄.gpr]) h₄.rd h₄.wr h₄.sp,
    seed_of fun l hl => (keep 4624 (.inl rfl) l hl).trans (h₃.val l hl).1,
    seed_of fun l hl => (keep _ (.inr rfl) l hl).trans (h₃.val l hl).2, fun k hk => ?_⟩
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
theorem wr_sub {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (h : Env wd s₀ s) {r : Region} (hr : Wr wd s₀ r) :
    ∃ r' ∈ s.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
  have L := lay wd
  rw [h.wr, hp.wr]
  rcases hr with ⟨o, n, ho, rfl⟩ | rfl | rfl
  · exact ⟨⟨S s₀, size wd⟩, by simp, o, rfl, by show o + n ≤ size wd; omega_using [ho, L]⟩
  · exact ⟨polyRegion (O0 s₀), by simp, 0, (BitVec.add_zero _).symm, by simp⟩
  · exact ⟨polyRegion (O1 s₀), by simp, 0, (BitVec.add_zero _).symm, by simp⟩

/-- What a callee reads and writes is ours. -/
theorem covers_of {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (h : Env wd s₀ s) {rd wr : List Region}
    (hrd : ∀ r ∈ rd, ∃ o n, o + n ≤ oSave wd ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩) (hwr : ∀ r ∈ wr, Wr wd s₀ r) :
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
theorem call_ok {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (h : Env wd s₀ s) {n : String} {c : Prog isa}
    {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hd : sdepth c ≤ 48) {rd wr : List Region} (hpre : k.pre (s.callEntry.withRegions rd wr))
    (hrd : ∀ r ∈ rd, ∃ o n, o + n ≤ oSave wd ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩)
    (hwr : ∀ r ∈ wr, Wr wd s₀ r) {Q : State → Prop}
    (hQ : ∀ s', Env wd s₀ s' → Frame (wr ++ [STK s₀]) s.mem s'.mem →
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
theorem x2_pre {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (g3 : s.gpr .r3 = S s₀ + BitVec.ofNat 64 4096)
    (g4 : s.gpr .r4 = S s₀ + BitVec.ofNat 64 4496) :
    Proof.Sha3.PPC64LE.X2.x2K.pre (s.callEntry.withRegions []
      [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩]) := by
  have L := lay wd
  have c3 := gpr_ce s [] [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩]
    (by decide : Reg.r3 ∉ linkRegs)
  have c4 := gpr_ce s [] [⟨S s₀ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩]
    (by decide : Reg.r4 ∉ linkRegs)
  refine ⟨rfl, ?_, ?_⟩
  · simp only [State.withRegions_wr, c3, c4, g3, g4, Proof.Sha3.PPC64LE.X2.pairR, Proof.Sha3.PPC64LE.X2.scrR]
  · simp only [c3, c4, g3, g4, Proof.Sha3.PPC64LE.X2.pairR, Proof.Sha3.PPC64LE.X2.scrR]
    exact s_disj hp (by decide) (by omega_using [L]) (by omega_using [L])

theorem x2_wr {wd : Bool} {s₀ : State} :
    ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 4096, 400⟩ : Region), ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩], Wr wd s₀ r := by
  have L := lay wd
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl ⟨4096, 400, by omega_using [L], rfl⟩
  · exact .inl ⟨4496, 128, by omega_using [L], rfl⟩

/-- A permutation of both states. -/
theorem x2_call {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (h : Env wd s₀ s)
    (g3 : s.gpr .r3 = S s₀ + BitVec.ofNat 64 4096) (g4 : s.gpr .r4 = S s₀ + BitVec.ofNat 64 4496) :
    WP isa (.call Impl.Sha3.PPC64LE.X2.name Impl.Sha3.PPC64LE.X2.code) s fun s' => Env wd s₀ s' ∧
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
structure CInv (wd : Bool) (s₀ s₁ : State) (o : Nat) (i : Nat) (s : State) : Prop where
  gpr : ∀ r, r ≠ .r9 → r ≠ .r10 → s.gpr r = s₁.gpr r
  lr : s.lr = s₁.lr
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  sp : s.sp = s₁.sp
  frame : Frame [⟨S s₀ + BitVec.ofNat 64 o, rate wd⟩, ⟨S s₀ + BitVec.ofNat 64 (o + 2048), rate wd⟩] s₁.mem s.mem
  val : ∀ l < i, s.mem.readW (S s₀ + BitVec.ofNat 64 (o + 8 * l)) 64 =
      s₁.mem.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l)) 64 ∧
    s.mem.readW (S s₀ + BitVec.ofNat 64 (o + (2048 + 8 * l))) 64 =
      s₁.mem.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l + 8)) 64

theorem copy_ok {wd : Bool} {s₀ s₁ : State} (hp : Pre wd s₀) {o : Nat} (ho' : o + 2048 + rate wd ≤ 4096)
    (g31 : s₁.gpr .r31 = S s₀) (g29 : s₁.gpr .r29 = S s₀ + BitVec.ofNat 64 o) (hwr : s₁.wr = s₀.wr) :
    WP isa (.block ((List.range (rl wd)).flatMap copyLane)) s₁ (CInv wd s₀ s₁ o (rl wd)) := by
  have L := lay wd
  refine wp_range_flatMap (M := isa) (CInv wd s₀ s₁ o) (fun l s hl h => ?_) (rl wd) (Nat.le_refl _) s₁
    ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have fs := hp.fs
  have hl' : l < 21 := by omega_using [hl, L]
  have h31 : s.gpr .r31 = S s₀ := (h.gpr _ (by decide) (by decide)).trans g31
  have h29 : s.gpr .r29 = S s₀ + BitVec.ofNat 64 o := (h.gpr _ (by decide) (by decide)).trans g29
  have wi : ∀ d, d + 8 ≤ size wd → InRegions s.wr (S s₀ + BitVec.ofNat 64 d) 8 := fun d hd => by
    rw [h.wr, hwr]; exact s_in hp hd
  have ri : ∀ d, d + 8 ≤ size wd → InRegions (s.rd ++ s.wr) (S s₀ + BitVec.ofNat 64 d) 8 := fun d hd => by
    obtain ⟨r, hr, hc⟩ := wi d hd; exact ⟨r, List.mem_append_right _ hr, hc⟩
  have i1 := ri (4096 + 16 * l) (by omega_using [hl', L])
  have i2 := ri (4096 + 16 * l + 8) (by omega_using [hl', L])
  have i3 := wi (o + 8 * l) (by omega_using [hl, ho', L])
  have i4 := wi (o + (2048 + 8 * l)) (by omega_using [hl, ho', L])
  have o1 : (4096 + 16 * l) % 8 = 0 ∧ 4096 + 16 * l < 32768 := by omega_using [hl']
  have o2 : (4096 + 16 * l + 8) % 8 = 0 ∧ 4096 + 16 * l + 8 < 32768 := by omega_using [hl']
  have o3 : (8 * l) % 8 = 0 ∧ 8 * l < 32768 := by omega_using [hl']
  have o4 : (2048 + 8 * l) % 8 = 0 ∧ 2048 + 8 * l < 32768 := by omega_using [hl']
  have keep : ∀ d, 4096 ≤ d → d + 8 ≤ 4496 →
      s.mem.readW (S s₀ + BitVec.ofNat 64 d) 64 = s₁.mem.readW (S s₀ + BitVec.ofNat 64 d) 64 := fun d h₁ h₂ =>
    h.frame.readW (Offset.contains (S s₀) (e := 4096) (k := 400) h₁ (by omega_using [h₂]) (by decide)) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact s_disj hp (by omega_using [ho']) (by omega_using [L]) (by omega_using [ho', L])
      · exact s_disj hp (by omega_using [ho']) (by omega_using [L]) (by omega_using [ho', L])) (by decide)
  prun [copyLane, Pair.oSt, Pair.oScr1, h31, h29, Offset.add_add, i1, i2, i3, i4, o1, o2, o3, o4]
  rw [keep _ (by omega_using []) (by omega_using [hl']), keep _ (by omega_using []) (by omega_using [hl'])]
  refine ⟨fun r h9 h10 => ?_, h.lr, h.rd, h.wr, h.sp, ?_, fun j hj => ?_⟩
  · simp only [RegUpd.gpr_write_of_ne _ _ h9, RegUpd.gpr_write_of_ne _ _ h10]
    exact h.gpr r h9 h10
  · exact (h.frame.writeW (List.mem_cons_self ..) _ (Offset.contains (S s₀) (by omega_using [])
      (by omega_using [hl, L]) (by omega_using [ho']))).writeW (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
      (Offset.contains (S s₀) (by omega_using []) (by omega_using [hl, L]) (by omega_using [ho']))
  · by_cases ej : j = l
    · subst ej
      rw [readW_writeW_off _ _ _ (by omega_using []) (by omega_using [hl', ho']) (by omega_using [hl', ho']),
        Mem.readW_writeW_self64, Mem.readW_writeW_self64]
      exact ⟨rfl, rfl⟩
    · have hj' : j < l := by omega_using [hj, ej]
      rw [readW_writeW_off _ _ _ (by omega_using [hj', hl']) (by omega_using [hj', hl', ho']) (by omega_using [hl', ho']),
        readW_writeW_off _ _ _ (by omega_using [hj', hl']) (by omega_using [hj', hl', ho']) (by omega_using [hl', ho']),
        readW_writeW_off _ _ _ (by omega_using [hj', hl']) (by omega_using [hj', hl', ho']) (by omega_using [hl', ho']),
        readW_writeW_off _ _ _ (by omega_using [hj', hl']) (by omega_using [hj', hl', ho']) (by omega_using [hl', ho'])]
      exact h.val j hj'

/-- Lane `l` of state `k`, where the code loads it. -/
theorem lane_read (m : Mem) (s₀ : State) {k l : Nat} (hl : l < 25) :
    (Proof.Sha3.stateX2At m (S s₀ + BitVec.ofNat 64 4096) k)[l]! =
      m.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l + 8 * k)) 64 := by
  rw [getElem!_pos _ l hl]
  simp only [Proof.Sha3.stateX2At, Vector.getElem_ofFn]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4096 + 8 * (2 * l + k) = 4096 + 16 * l + 8 * k by omega_using []]

/-- Bytes in memory that are the stream's. -/
theorem bytes_out {wd : Bool} {m : Mem} {p : Addr} {Bs : List Byte} {n : Nat}
    (h : ∀ q < n, m (p + BitVec.ofNat 64 q) = outByte wd Bs q) :
    Spec.Sha3.bytesAt m p n = out wd Bs n :=
  VG.Proof.MlKem.bytesAt_eq (out_length wd Bs n) fun q hq => by
    rw [h q hq, ← out_getD wd Bs hq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [out_length]; exact hq), Option.getD_some]

/-- A block of stream `k`'s output, from its state after `h + 1` permutations. -/
theorem out_step {wd : Bool} {s₀ : State} {m₂ m₃ : Mem} {h k : Nat}
    (hst : Proof.Sha3.stateX2At m₂ (S s₀ + BitVec.ofNat 64 4096) k =
      Proof.Sha3.iterF (h + 1) (A0 wd (B wd s₀ k)))
    (hv : ∀ l < rl wd, m₃.readW (S s₀ + BitVec.ofNat 64 (840 + rate wd * h + 2048 * k + 8 * l)) 64 =
      m₂.readW (S s₀ + BitVec.ofNat 64 (4096 + 16 * l + 8 * k)) 64)
    (hprev : Spec.Sha3.bytesAt m₃ (S s₀ + BitVec.ofNat 64 (840 + 2048 * k)) (rate wd * h) =
      out wd (B wd s₀ k) (rate wd * h)) :
    Spec.Sha3.bytesAt m₃ (S s₀ + BitVec.ofNat 64 (840 + 2048 * k)) (rate wd * h + rate wd) =
      out wd (B wd s₀ k) (rate wd * h + rate wd) := by
  have L := lay wd
  refine bytes_out fun q hq => ?_
  by_cases hq' : q < rate wd * h
  · rw [← VG.Proof.MlKem.bytesAt_getD m₃ _ hq', hprev, out_getD _ _ hq']
  · obtain ⟨p', rfl⟩ : ∃ p', q = rate wd * h + p' := ⟨q - rate wd * h, by omega_using [hq']⟩
    have hp' : p' < rate wd := by omega_using [hq]
    have hp21 : p' < 8 * rl wd := by omega_using [hp', L]
    rw [outByte_A0 (B_length wd s₀ k) hp', ← hst, Offset.add_add,
      show 840 + 2048 * k + (rate wd * h + p') = (840 + rate wd * h + 2048 * k) + p' by omega_using [],
      ← Offset.add_add,
      bytes_of_words (m := m₃) (q := S s₀ + BitVec.ofNat 64 (840 + rate wd * h + 2048 * k))
        (W := fun l => (Proof.Sha3.stateX2At m₂ (S s₀ + BitVec.ofNat 64 4096) k)[l]!) (n := rl wd)
        (fun l hl => by rw [Offset.add_add, lane_read _ _ (by omega_using [hl, L])]; exact hv l hl) hp21]
    rfl

/-- After `h` blocks of each stream. -/
structure XInv (wd : Bool) (s₀ : State) (nb h : Nat) (s : State) : Prop where
  env : Env wd s₀ s
  seed0 : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 4624) (seedLen wd) = B wd s₀ 0
  seed1 : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 (oSeed1 wd)) (seedLen wd) = B wd s₀ 1
  st : ∀ k < 2, Proof.Sha3.stateX2At s.mem (S s₀ + BitVec.ofNat 64 4096) k =
    Proof.Sha3.iterF h (A0 wd (B wd s₀ k))
  r29 : s.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + rate wd * h)
  r30 : s.gpr .r30 = BitVec.ofNat 64 (nb - h)
  out : ∀ k < 2, Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 (840 + 2048 * k)) (rate wd * h) =
    out wd (B wd s₀ k) (rate wd * h)
  hh : h ≤ nb

/-- Bytes of `scratch` through writes of other parts of it, and of the stack. -/
theorem sbytes_frame {wd : Bool} {s₀ : State} (hp : Pre wd s₀) {m m' : Mem} {rs : List Region}
    (hf : Frame rs m m') {o n : Nat} (hn : o + n ≤ size wd)
    (hrs : ∀ r ∈ rs, r = STK s₀ ∨ ∃ o' n', (o + n ≤ o' ∨ o' + n' ≤ o) ∧ o' + n' ≤ size wd ∧
      r = ⟨S s₀ + BitVec.ofNat 64 o', n'⟩) :
    Spec.Sha3.bytesAt m' (S s₀ + BitVec.ofNat 64 o) n = Spec.Sha3.bytesAt m (S s₀ + BitVec.ofNat 64 o) n := by
  have L := lay wd
  refine VG.Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by omega_using [hn, L])
  rcases hrs r hr with rfl | ⟨o', n', h₁, h₂, rfl⟩
  · exact (hp.b_s.sub_right (s_sub hn)).symm
  · exact s_disj hp h₁ hn h₂

/-- What the permutation writes. -/
theorem x2_regions {wd : Bool} {s₀ : State} {o n : Nat} (h : o + n ≤ 4096 ∨ 4624 ≤ o) :
    ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 4096, 400⟩ : Region), ⟨S s₀ + BitVec.ofNat 64 4496, 128⟩, STK s₀],
    r = STK s₀ ∨ ∃ o' n', (o + n ≤ o' ∨ o' + n' ≤ o) ∧ o' + n' ≤ size wd ∧ r = ⟨S s₀ + BitVec.ofNat 64 o', n'⟩ := by
  have L := lay wd
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr ⟨4096, 400, by omega_using [h], by omega_using [L], rfl⟩
  · exact .inr ⟨4496, 128, by omega_using [h], by omega_using [L], rfl⟩
  · exact .inl rfl

/-- What a copy writes. -/
theorem copy_regions {wd : Bool} {s₀ : State} {o n c : Nat} (hc : c + 2048 + rate wd ≤ 4096)
    (h : (o + n ≤ c ∨ c + rate wd ≤ o) ∧ (o + n ≤ c + 2048 ∨ c + 2048 + rate wd ≤ o)) :
    ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 c, rate wd⟩ : Region), ⟨S s₀ + BitVec.ofNat 64 (c + 2048), rate wd⟩],
    r = STK s₀ ∨ ∃ o' n', (o + n ≤ o' ∨ o' + n' ≤ o) ∧ o' + n' ≤ size wd ∧ r = ⟨S s₀ + BitVec.ofNat 64 o', n'⟩ := by
  have L := lay wd
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inr ⟨c, rate wd, h.1, by omega_using [hc, L], rfl⟩
  · exact .inr ⟨c + 2048, rate wd, h.2, by omega_using [hc, L], rfl⟩

theorem args_ok {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (h : Env wd s₀ s) :
    WP isa (.block [.addi .r3 .r31 oSt, .addi .r4 .r31 oX2]) s fun s' => Env wd s₀ s' ∧ s'.mem = s.mem ∧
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

theorem step_regs {wd : Bool} {s₀ s : State} (h : Env wd s₀ s) {nb h' : Nat} (hh : h' < nb)
    (g29 : s.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + rate wd * h')) (g30 : s.gpr .r30 = BitVec.ofNat 64 (nb - h')) :
    WP isa (.block [.addi .r29 .r29 (rate wd), .subi .r30 .r30 1]) s fun s' => Env wd s₀ s' ∧ s'.mem = s.mem ∧
      s'.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + rate wd * h' + rate wd) ∧
      s'.gpr .r30 = BitVec.ofNat 64 (nb - (h' + 1)) := by
  have e30 := ofNat_pred hh
  have e29 : S s₀ + BitVec.ofNat 64 (840 + rate wd * h') + BitVec.ofNat 64 (rate wd) =
      S s₀ + BitVec.ofNat 64 (840 + rate wd * h' + rate wd) := Offset.add_add_eq _ rfl
  have hr : rate wd < 32768 := by cases wd <;> decide
  have hk : WP isa (.block [.addi .r29 .r29 (rate wd), .subi .r30 .r30 1]) s fun s' => s'.mem = s.mem ∧
      s'.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + rate wd * h' + rate wd) ∧
      s'.gpr .r30 = BitVec.ofNat 64 (nb - (h' + 1)) ∧
      (∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    prun [g29, g30, e29, e30, hr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl |
      (intro r _ a b; simp only [RegUpd.gpr_write_of_ne _ _ a, RegUpd.gpr_write_of_ne _ _ b])
  exact WP.mono hk fun s' ⟨m, g29', g30', gp, rd, wr, sp⟩ => ⟨h.regs' m gp rd wr sp, m, g29', g30'⟩

theorem pres_r9 : ∀ r ∈ preserved, r ≠ .r9 ∧ r ≠ .r10 := by decide

/-- The bound on the number of blocks: `nb` of each stream fit before the
second stream's working space. -/
theorem nb_le {wd : Bool} {nb : Nat} (h : 840 + rate wd * nb ≤ 2048) : nb ≤ 8 := by
  rcases shape wd with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [rate, e] at h <;> omega_using [h]

/-- A permutation of both states and a block of each stream. -/
theorem body_ok {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) {nb h : Nat} (hnb : 840 + rate wd * nb ≤ 2048)
    (hh : h < nb) (hx : XInv wd s₀ nb h s) :
    WP isa (xofBody wd) s fun s' => XInv wd s₀ nb (h + 1) s' ∧ (s'.gpr .r30 != 0) = decide (h + 1 ≠ nb) := by
  have L := lay wd
  have hm : rate wd * h + rate wd ≤ rate wd * nb := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh
  have es : rate wd * (h + 1) = rate wd * h + rate wd := Nat.mul_succ _ _
  refine WP.seq (WP.mono (args_ok hp hx.env) fun s₁ ⟨e₁, m₁, g3, g4, g29, g30⟩ => WP.seq ?_)
  refine WP.mono (x2_call hp e₁ g3 g4) fun s₂ ⟨e₂, f₂, gp₂, st₂⟩ => ?_
  rw [WP.block_append_iff]
  have g29' : s₂.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + rate wd * h) := (gp₂ _ (by decide)).trans (g29.trans hx.r29)
  have g30' : s₂.gpr .r30 = BitVec.ofNat 64 (nb - h) := (gp₂ _ (by decide)).trans (g30.trans hx.r30)
  have hc : 840 + rate wd * h + 2048 + rate wd ≤ 4096 := by omega_using [hm, hnb]
  refine WP.mono (copy_ok hp (o := 840 + rate wd * h) hc e₂.r31 g29' e₂.wr) fun s₃ c₃ => ?_
  have e₃ : Env wd s₀ s₃ := e₂.frame hp c₃.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inl (.inl ⟨_, rate wd, by omega_using [hc, L], rfl⟩)
      · exact .inl (.inl ⟨_, rate wd, by omega_using [hc, L], rfl⟩))
    (fun r hr => c₃.gpr r (pres_r9 r hr).1 (pres_r9 r hr).2) c₃.rd c₃.wr c₃.sp
  refine WP.mono (step_regs e₃ hh ((c₃.gpr _ (by decide) (by decide)).trans g29')
    ((c₃.gpr _ (by decide) (by decide)).trans g30')) fun s₄ ⟨e₄, m₄, g29'', g30''⟩ =>
      ⟨⟨e₄, ?_, ?_, ?_, by rw [g29'', es, Nat.add_assoc], g30'', ?_, by omega_using [hh]⟩, ?_⟩
  · rw [m₄, sbytes_frame hp c₃.frame (o := 4624) (n := seedLen wd) (by omega_using [L])
      (copy_regions hc (by omega_using [hm, hnb, L])),
      sbytes_frame hp f₂ (o := 4624) (n := seedLen wd) (by omega_using [L]) (x2_regions (by omega_using [])), m₁]
    exact hx.seed0
  · rw [m₄, sbytes_frame hp c₃.frame (o := oSeed1 wd) (n := seedLen wd) (by omega_using [L])
      (copy_regions hc (by omega_using [hm, hnb, L])),
      sbytes_frame hp f₂ (o := oSeed1 wd) (n := seedLen wd) (by omega_using [L]) (x2_regions (by omega_using [L])), m₁]
    exact hx.seed1
  · intro k hk
    rw [m₄, Proof.Sha3.PPC64LE.X2.stateX2_frame c₃.frame (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact s_disj hp (by omega_using [hc]) (by omega_using [L]) (by omega_using [hc, L])) hk,
      st₂ k hk, m₁, hx.st k hk]
    rfl
  · intro k hk
    have hst : Proof.Sha3.stateX2At s₂.mem (S s₀ + BitVec.ofNat 64 4096) k =
        Proof.Sha3.iterF (h + 1) (A0 wd (B wd s₀ k)) := by
      rw [st₂ k hk, m₁, hx.st k hk]; rfl
    rw [m₄, es]
    refine out_step hst (fun l hl => ?_) ?_
    · rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
      · exact (c₃.val l hl).1
      · rw [show 840 + rate wd * h + 2048 * 1 + 8 * l = 840 + rate wd * h + (2048 + 8 * l) by omega_using []]
        exact (c₃.val l hl).2
    · have hk' : 840 + 2048 * k + rate wd * h ≤ size wd := by omega_using [hk, hm, hnb, L]
      rw [sbytes_frame hp c₃.frame (o := 840 + 2048 * k) (n := rate wd * h) hk'
          (copy_regions hc (by omega_using [hk, hm, hnb])),
        sbytes_frame hp f₂ (o := 840 + 2048 * k) (n := rate wd * h) hk' (x2_regions (by omega_using [hk, hm, hnb])), m₁]
      exact hx.out k hk
  · rw [g30'']
    exact (by decide : ∀ n < 9, ∀ h < n, (BitVec.ofNat 64 (n - (h + 1)) != 0) = decide (h + 1 ≠ n)) nb
      (by have := nb_le hnb; omega_using [this]) h hh

/-- The stream's first blocks. -/
theorem xinit_ok {wd : Bool} {s₀ s : State} {nb : Nat} (hnb : 840 + rate wd * nb ≤ 2048) (h : Entered wd s₀ s) :
    WP isa (.block [.addi .r29 .r31 840, .li .r30 nb]) s (XInv wd s₀ nb 0) := by
  have hk : WP isa (.block [.addi .r29 .r31 840, .li .r30 nb]) s fun s' => s'.mem = s.mem ∧
      s'.gpr .r29 = S s₀ + BitVec.ofNat 64 840 ∧ s'.gpr .r30 = BitVec.ofNat 64 nb ∧
      (∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    have hl : nb < 2 ^ 15 := by have := nb_le hnb; omega_using [this]
    prun [h.env.r31, hl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl |
      (intro r _ a b; simp only [RegUpd.gpr_write_of_ne _ _ a, RegUpd.gpr_write_of_ne _ _ b])
  refine WP.mono hk fun s₁ ⟨m, g29, g30, gp, rd, wr, sp⟩ => ?_
  exact ⟨h.env.regs' m gp rd wr sp, m ▸ h.seed0, m ▸ h.seed1, fun k hk => by rw [m, h.st k hk]; rfl,
    by rw [g29, Nat.mul_zero], g30,
    fun k _ => by
      rw [Nat.mul_zero, List.eq_nil_of_length_eq_zero (VG.Proof.MlKem.bytesAt_length _ _ _),
        List.eq_nil_of_length_eq_zero (out_length _ _ _)], Nat.zero_le _⟩

theorem xof_ok {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) {nb : Nat} (hnb0 : 0 < nb)
    (hnb : 840 + rate wd * nb ≤ 2048) (h : Entered wd s₀ s) :
    WP isa (xofN wd nb) s (XInv wd s₀ nb nb) :=
  WP.seq (WP.mono (xinit_ok hnb h) fun _ h₀ =>
    wp_loop_nz (XInv wd s₀ nb) (N := nb) hnb0 (fun _ hi _ hs => body_ok hp hnb hi hs) (fun _ h => h) h₀)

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

/-- The seed of a sampler from a stream: `seedLen` bytes at `r3`. -/
abbrev FB (wd : Bool) (V : State) : List Byte := Spec.Sha3.bytesAt V.mem (Sample.SEED V) (seedLen wd)

/-- What the function gives a sampler from a stream: `vg_mlkem_sample_ntt`'s
precondition (`Sample.Pre`), with a seed of `seedLen` bytes. -/
structure FPre (wd : Bool) (s₀ : State) : Prop where
  sp48 : 48 ≤ s₀.sp.toNat
  rd : s₀.rd = [⟨Sample.SEED s₀, seedLen wd⟩]
  wr : s₀.wr = [polyRegion (Sample.A s₀), ⟨Sample.S s₀, 2048⟩]
  seed_a : (⟨Sample.SEED s₀, seedLen wd⟩ : Region).Disjoint (polyRegion (Sample.A s₀))
  seed_s : (⟨Sample.SEED s₀, seedLen wd⟩ : Region).Disjoint ⟨Sample.S s₀, 2048⟩
  a_s : (polyRegion (Sample.A s₀)).Disjoint ⟨Sample.S s₀, 2048⟩
  b_seed : (Sample.STK s₀).Disjoint ⟨Sample.SEED s₀, seedLen wd⟩
  b_a : (Sample.STK s₀).Disjoint (polyRegion (Sample.A s₀))
  b_s : (Sample.STK s₀).Disjoint ⟨Sample.S s₀, 2048⟩
  fseed : (Sample.SEED s₀).toNat + seedLen wd ≤ 2 ^ 64
  fa : (Sample.A s₀).toNat + 1024 ≤ 2 ^ 64
  fs : (Sample.S s₀).toNat + 2048 ≤ 2 ^ 64

/-- With SHAKE128's seeds, `vg_mlkem_sample_ntt`'s precondition. -/
theorem FPre.pre {s₀ : State} (h : FPre false s₀) : Sample.Pre s₀ :=
  ⟨h.sp48, h.rd, h.wr, h.seed_a, h.seed_s, h.a_s, h.b_seed, h.b_a, h.b_s, h.fseed, h.fa, h.fs⟩

/-- A sampler from the stream already in its working space, which the
function calls on each stream, as `vg_mlkem_sample_ntt_from`: the seed in
`r3`, the output in `r4`, its working space of 2048 bytes in `r5`, with the
first `rate nb` bytes of the seed's stream at `r5 + 840` (`FPre`); what its
result in `r3` (`R`) and its output (`P`) say of the seed, and its contract. -/
structure FromFn (wd : Bool) where
  name : String
  code : Prog isa
  nb : Nat
  nb_pos : 0 < nb
  nb_le : 840 + rate wd * nb ≤ 2048
  R : List Byte → BitVec 64 → Prop
  P : List Byte → Mem → Addr → Prop
  P_frame : ∀ {B : List Byte} {m m' : Mem} {O : Addr} {rs : List Region}, Frame rs m m' →
    (∀ r ∈ rs, (polyRegion O).Disjoint r) → P B m O → P B m' O
  k : Contract isa
  k_ok : ∀ s, k.pre s → ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ k.post s s'
  depth : sdepth code ≤ 48
  view : ∀ V, FPre wd V →
    Spec.Sha3.bytesAt V.mem (Sample.S V + BitVec.ofNat 64 840) (rate wd * nb) = out wd (FB wd V) (rate wd * nb) →
      k.pre V
  post : ∀ V V', k.pre V → k.post V V' → R (FB wd V) (V'.gpr .r3) ∧ P (FB wd V) V'.mem (Sample.A V)

/-- `vg_mlkem_sample_ntt_from`, on three blocks of each stream. -/
def mlkemFrom : FromFn false where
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
  view _ hp hb := ⟨hp.pre, by rw [out_false] at hb; exact hb⟩
  post _ _ _ h := h

/-- A part of `scratch` does not wrap around. -/
theorem s_fit {wd : Bool} {s₀ : State} (hp : Pre wd s₀) {o n : Nat} (h : o + n ≤ size wd) (hn : 0 < n) :
    (S s₀ + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by
  have := hp.fs
  have L := lay wd
  rw [Offset.toNat_add_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega_using [h, L]),
    Nat.mod_eq_of_lt (by omega_using [h, L, this, hn])]
  omega_using [h, L, this]

/-- The regions of a sampler's call: the seed at `scratch + so`, the output
`O` and the working space at `scratch + sc`. -/
abbrev fromRd (wd : Bool) (s₀ : State) (so : Nat) : List Region := [⟨S s₀ + BitVec.ofNat 64 so, seedLen wd⟩]
abbrev fromWr (s₀ : State) (sc : Nat) (O : Addr) : List Region :=
  [polyRegion O, ⟨S s₀ + BitVec.ofNat 64 sc, 2048⟩]

/-- What a call of a sampler needs of the caller. -/
structure FromArgs (wd : Bool) (s₀ s : State) (so sc : Nat) (O : Addr) (L : Nat) : Prop where
  hso : so + seedLen wd ≤ oSave wd
  hsc : sc + 2048 ≤ oSave wd
  hsep : so + seedLen wd ≤ sc ∨ sc + 2048 ≤ so
  hO : O = O0 s₀ ∨ O = O1 s₀
  g3 : s.gpr .r3 = S s₀ + BitVec.ofNat 64 so
  g4 : s.gpr .r4 = O
  g5 : s.gpr .r5 = S s₀ + BitVec.ofNat 64 sc
  buf : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 (sc + 840)) L =
    out wd (Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) (seedLen wd)) L

theorem FromArgs.wr {wd : Bool} {s₀ s : State} {so sc : Nat} {O : Addr} {L : Nat}
    (ha : FromArgs wd s₀ s so sc O L) : ∀ r ∈ fromWr s₀ sc O, Wr wd s₀ r := by
  intro r hr
  simp only [fromWr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rcases ha.hO with rfl | rfl; exacts [.inr (.inl rfl), .inr (.inr rfl)]
  · exact .inl ⟨sc, 2048, ha.hsc, rfl⟩

theorem FromArgs.rd {wd : Bool} {s₀ s : State} {so sc : Nat} {O : Addr} {L : Nat}
    (ha : FromArgs wd s₀ s so sc O L) :
    ∀ r ∈ fromRd wd s₀ so, ∃ o n, o + n ≤ oSave wd ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩ :=
  fun _ hr => ⟨so, seedLen wd, ha.hso, List.mem_singleton.mp hr⟩

/-- The sampler's precondition, its seed and its output, from its arguments. -/
theorem from_view {wd : Bool} {s₀ s : State} (hp : Pre wd s₀) (h : Env wd s₀ s) {so sc : Nat} {O : Addr}
    {L : Nat} (ha : FromArgs wd s₀ s so sc O L) :
    FPre wd (s.callEntry.withRegions (fromRd wd s₀ so) (fromWr s₀ sc O)) ∧
      Spec.Sha3.bytesAt (s.callEntry.withRegions (fromRd wd s₀ so) (fromWr s₀ sc O)).mem
        (Sample.S (s.callEntry.withRegions (fromRd wd s₀ so) (fromWr s₀ sc O)) + BitVec.ofNat 64 840) L =
        out wd (FB wd (s.callEntry.withRegions (fromRd wd s₀ so) (fromWr s₀ sc O))) L ∧
      FB wd (s.callEntry.withRegions (fromRd wd s₀ so) (fromWr s₀ sc O)) =
        Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) (seedLen wd) ∧
      Sample.A (s.callEntry.withRegions (fromRd wd s₀ so) (fromWr s₀ sc O)) = O := by
  have e := lay wd
  obtain ⟨hso, hsc, hsep, hO, g3, g4, g5, hbuf⟩ := ha
  have hOs : (polyRegion O).Disjoint ⟨S s₀, size wd⟩ := by rcases hO with rfl | rfl; exacts [hp.o0_s, hp.o1_s]
  have hOb : (STK s₀).Disjoint (polyRegion O) := by rcases hO with rfl | rfl; exacts [hp.b_o0, hp.b_o1]
  have hOf : O.toNat + 1024 ≤ 2 ^ 64 := by rcases hO with rfl | rfl; exacts [hp.fo0, hp.fo1]
  let V := s.callEntry.withRegions (fromRd wd s₀ so) (fromWr s₀ sc O)
  have eS : Sample.SEED V = S s₀ + BitVec.ofNat 64 so := (gpr_ce s _ _ (by decide : Reg.r3 ∉ linkRegs)).trans g3
  have eA : Sample.A V = O := (gpr_ce s _ _ (by decide : Reg.r4 ∉ linkRegs)).trans g4
  have eC : Sample.S V = S s₀ + BitVec.ofNat 64 sc := (gpr_ce s _ _ (by decide : Reg.r5 ∉ linkRegs)).trans g5
  have eb : Sample.STK V = STK s₀ := by
    simp only [V, Sample.STK, STK, State.withRegions_sp, State.callEntry_sp, h.sp]
  have eB : FB wd V = Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) (seedLen wd) := by
    show Spec.Sha3.bytesAt s.mem (Sample.SEED V) (seedLen wd) = _
    rw [eS]
  have hpre : FPre wd V := by
    refine ⟨by simp only [V, State.withRegions_sp, State.callEntry_sp, h.sp]; exact hp.sp48,
      by simp only [V, eS, State.withRegions_rd], by simp only [V, eA, eC, State.withRegions_wr],
      by rw [eS, eA]; exact (hOs.sub_right (s_sub (by omega_using [hso, e]))).symm,
      by rw [eS, eC]; exact s_disj hp hsep (by omega_using [hso, e]) (by omega_using [hsc, e]),
      by rw [eA, eC]; exact hOs.sub_right (s_sub (by omega_using [hsc, e])),
      by rw [eb, eS]; exact hp.b_s.sub_right (s_sub (by omega_using [hso, e])),
      by rw [eb, eA]; exact hOb,
      by rw [eb, eC]; exact hp.b_s.sub_right (s_sub (by omega_using [hsc, e])),
      by rw [eS]; exact s_fit hp (by omega_using [hso, e]) (by omega_using [e]),
      by rw [eA]; exact hOf,
      by rw [eC]; exact s_fit hp (by omega_using [hsc, e]) (by decide)⟩
  have hbuf' : Spec.Sha3.bytesAt V.mem (Sample.S V + BitVec.ofNat 64 840) L = out wd (FB wd V) L := by
    show Spec.Sha3.bytesAt s.mem _ L = _
    rw [eC, eB, Offset.add_add]; exact hbuf
  exact ⟨hpre, hbuf', eB, eA⟩

/-- The sampler `F` on the seed at `scratch + so`, into `O`, with the
working space at `scratch + sc` holding the stream. -/
theorem from_call {wd : Bool} (F : FromFn wd) {s₀ s : State} (hp : Pre wd s₀) (h : Env wd s₀ s) {so sc : Nat}
    {O : Addr} (ha : FromArgs wd s₀ s so sc O (rate wd * F.nb)) {Q : State → Prop}
    (hQ : ∀ s', Env wd s₀ s' →
      Frame [polyRegion O, ⟨S s₀ + BitVec.ofNat 64 sc, 2048⟩, STK s₀] s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      F.R (Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) (seedLen wd)) (s'.gpr .r3) →
      F.P (Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 so) (seedLen wd)) s'.mem O → Q s') :
    WP isa (.call F.name F.code) s Q := by
  obtain ⟨hpre, hbuf, eB, eA⟩ := from_view hp h ha
  have hk := F.view _ hpre hbuf
  refine call_ok hp h (k := F.k) F.k_ok F.depth hk ha.rd ha.wr fun s' he hf hcs hpost => ?_
  obtain ⟨h1, h2⟩ := F.post _ _ hk hpost
  rw [State.withRegions_gpr, eB] at h1
  rw [State.withRegions_mem, eA, eB] at h2
  exact hQ s' he hf hcs h1 h2

section
variable {wd : Bool} (F : FromFn wd)

/-- After both streams are sampled. -/
structure SDone (s₀ s : State) : Prop where
  env : Env wd s₀ s
  r29 : F.R (B wd s₀ 0) (s.gpr .r29)
  r3 : F.R (B wd s₀ 1) (s.gpr .r3)
  a0 : F.P (B wd s₀ 0) s.mem (O0 s₀)
  a1 : F.P (B wd s₀ 1) s.mem (O1 s₀)

theorem pres_r345 : ∀ r ∈ preserved, r ≠ .r3 ∧ r ≠ .r4 ∧ r ≠ .r5 := by decide

/-- Before the first stream's sampling. -/
def F1 (s₀ t : State) : Prop := XInv wd s₀ F.nb F.nb t ∧ FromArgs wd s₀ t 4624 0 (O0 s₀) (rate wd * F.nb)

/-- After the first stream's sampling. -/
structure F2 (s₀ t : State) : Prop where
  env : Env wd s₀ t
  r3 : F.R (B wd s₀ 0) (t.gpr .r3)
  a0 : F.P (B wd s₀ 0) t.mem (O0 s₀)
  seed1 : Spec.Sha3.bytesAt t.mem (S s₀ + BitVec.ofNat 64 (oSeed1 wd)) (seedLen wd) = B wd s₀ 1
  out1 : Spec.Sha3.bytesAt t.mem (S s₀ + BitVec.ofNat 64 (2048 + 840)) (rate wd * F.nb) =
    out wd (B wd s₀ 1) (rate wd * F.nb)

/-- Before the second stream's sampling. -/
structure F3 (s₀ t : State) : Prop where
  env : Env wd s₀ t
  r29 : F.R (B wd s₀ 0) (t.gpr .r29)
  a0 : F.P (B wd s₀ 0) t.mem (O0 s₀)
  args : FromArgs wd s₀ t (oSeed1 wd) 2048 (O1 s₀) (rate wd * F.nb)
  seed1 : Spec.Sha3.bytesAt t.mem (S s₀ + BitVec.ofNat 64 (oSeed1 wd)) (seedLen wd) = B wd s₀ 1

theorem s1_ok {s₀ s : State} (hp : Pre wd s₀) (hx : XInv wd s₀ F.nb F.nb s) :
    WP isa (.block [.addi .r3 .r31 oSeed0, mov .r4 .r27, mov .r5 .r31]) s (F1 F s₀) := by
  have h := hx.env
  have L := lay wd
  have hk₁ : WP isa (.block [.addi .r3 .r31 oSeed0, mov .r4 .r27, mov .r5 .r31]) s fun s' => s'.mem = s.mem ∧
      s'.gpr .r3 = S s₀ + BitVec.ofNat 64 4624 ∧ s'.gpr .r4 = O0 s₀ ∧ s'.gpr .r5 = S s₀ ∧
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    prun [Pair.oSeed0, h.r31, h.r27]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl | pres_tac
  refine WP.mono hk₁ fun s₁ ⟨m₁, g3, g4, g5, gp, rd, wr, sp⟩ => ⟨⟨h.regs hp m₁ gp rd wr sp, m₁ ▸ hx.seed0,
    m₁ ▸ hx.seed1, fun k hk => m₁ ▸ hx.st k hk, (gp _ (by decide)).trans hx.r29, (gp _ (by decide)).trans hx.r30,
    fun k hk => m₁ ▸ hx.out k hk, hx.hh⟩, by omega_using [L], by omega_using [L], by omega_using [L], .inl rfl, g3, g4,
    by rw [g5]; exact (BitVec.add_zero _).symm, ?_⟩
  rw [m₁, hx.seed0]; exact hx.out 0 (by decide)

theorem c1_ok {s₀ s : State} (hp : Pre wd s₀) (h : F1 F s₀ s) : WP isa (.call F.name F.code) s (F2 F s₀) := by
  have L := lay wd
  have hnb := F.nb_le
  obtain ⟨hx, ha⟩ := h
  refine from_call F hp hx.env ha fun s₂ h₂ hf₂ _ f₂ p₂ => ?_
  rw [hx.seed0] at f₂ p₂
  have fr : ∀ {o n : Nat}, 2048 ≤ o → o + n ≤ size wd →
      Spec.Sha3.bytesAt s₂.mem (S s₀ + BitVec.ofNat 64 o) n = Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 o) n :=
    fun {o n} h₁ h₂ => by
      refine VG.Proof.MlKem.bytesAt_frame hf₂ (fun r hr => ?_) (by omega_using [h₂, L])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hp.o0_s.sub_right (s_sub h₂)).symm
      · exact s_disj hp (.inr (by omega_using [h₁])) h₂ (by omega_using [L])
      · exact (hp.b_s.sub_right (s_sub h₂)).symm
  exact ⟨h₂, f₂, p₂, by rw [fr (by omega_using [L]) (by omega_using [L])]; exact hx.seed1,
    by rw [fr (by omega_using []) (by omega_using [hnb, L])]; exact hx.out 1 (by decide)⟩

theorem s2_ok {s₀ s : State} (h : F2 F s₀ s) :
    WP isa (.block [mov .r29 .r3, .addi .r3 .r31 (oSeed1 wd), mov .r4 .r28, .addi .r5 .r31 oScr1]) s (F3 F s₀) := by
  have e := h.env
  have L := lay wd
  have hs1 : oSeed1 wd < 32768 := by omega_using [L]
  have hk₂ : WP isa (.block [mov .r29 .r3, .addi .r3 .r31 (oSeed1 wd), mov .r4 .r28, .addi .r5 .r31 oScr1]) s
      fun s' => s'.mem = s.mem ∧ s'.gpr .r29 = s.gpr .r3 ∧
      s'.gpr .r3 = S s₀ + BitVec.ofNat 64 (oSeed1 wd) ∧ s'.gpr .r4 = O1 s₀ ∧ s'.gpr .r5 = S s₀ + BitVec.ofNat 64 2048 ∧
      (∀ r ∈ preserved, r ≠ .r29 → r ≠ .r30 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.sp = s.sp := by
    prun [Pair.oScr1, e.r31, e.r28, hs1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | rfl |
      (intro r hr a _; obtain ⟨b3, b4, b5⟩ := pres_r345 r hr; simp only [RegUpd.gpr_write_of_ne _ _ a,
        RegUpd.gpr_write_of_ne _ _ b3, RegUpd.gpr_write_of_ne _ _ b4, RegUpd.gpr_write_of_ne _ _ b5])
  refine WP.mono hk₂ fun s₃ ⟨m₃, g29, g3, g4, g5, gp, rd, wr, sp⟩ =>
    ⟨e.regs' m₃ gp rd wr sp, g29 ▸ h.r3, m₃ ▸ h.a0,
      ⟨by omega_using [L], by omega_using [L], by omega_using [L], .inr rfl, g3, g4, g5, ?_⟩, m₃ ▸ h.seed1⟩
  rw [m₃, h.seed1]; exact h.out1

theorem c2_ok {s₀ s : State} (hp : Pre wd s₀) (h : F3 F s₀ s) : WP isa (.call F.name F.code) s (SDone F s₀) := by
  have L := lay wd
  refine from_call F hp h.env h.args fun s₄ h₄ hf₄ hcs₄ f₄ p₄ => ?_
  rw [h.seed1] at f₄ p₄
  refine ⟨h₄, by rw [hcs₄ _ (by decide)]; exact h.r29, f₄, ?_, p₄⟩
  refine F.P_frame hf₄ (fun r hr => ?_) h.a0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hp.o0_o1
  · exact hp.o0_s.sub_right (s_sub (by omega_using [L]))
  · exact hp.b_o0.symm

theorem streams_ok {s₀ s : State} (hp : Pre wd s₀) (hx : XInv wd s₀ F.nb F.nb s) :
    WP isa (streamsOf wd (.call F.name F.code)) s (SDone F s₀) :=
  WP.seq (WP.mono (s1_ok F hp hx) fun _ h₁ => WP.seq (WP.mono (c1_ok F hp h₁) fun _ h₂ =>
    WP.seq (WP.mono (s2_ok F h₂) fun _ h₃ => c2_ok F hp h₃)))

/-! ## The end -/

/-- What the function leaves. -/
structure Done (s₀ s : State) : Prop where
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  r3 : F.R (B wd s₀ 0) (s.gpr .r3)
  r4 : F.R (B wd s₀ 1) (s.gpr .r4)
  a0 : F.P (B wd s₀ 0) s.mem (O0 s₀)
  a1 : F.P (B wd s₀ 1) s.mem (O1 s₀)

theorem finish_ok {s₀ s : State} (hp : Pre wd s₀) (h : SDone F s₀ s) : WP isa (.block (finish wd)) s (Done F s₀) := by
  have e := h.env
  have L := lay wd
  have ld : ∀ o, o + 8 ≤ size wd → InRegions (s.rd ++ s.wr) (S s₀ + BitVec.ofNat 64 o) 8 := fun o h₂ => by
    obtain ⟨r, hr, hc⟩ := s_in hp (o := o) (n := 8) h₂
    exact ⟨r, List.mem_append_right _ (by rw [e.wr]; exact hr), hc⟩
  have i0 := ld (oSave wd) (by omega_using [L])
  have i1 := ld (oSave wd + 8) (by omega_using [L])
  have i2 := ld (oSave wd + 16) (by omega_using [L])
  have i3 := ld (oSave wd + 24) (by omega_using [L])
  have i4 := ld (oSave wd + 32) (by omega_using [L])
  have i5 := ld (oSave wd + 40) (by omega_using [L])
  have a1 : oSave wd % 8 = 0 ∧ oSave wd < 32768 := by cases wd <;> decide
  have a2 := save_offs wd 8 (by simp)
  have a3 := save_offs wd 16 (by simp)
  have a4 := save_offs wd 24 (by simp)
  have a5 := save_offs wd 32 (by simp)
  have a6 := save_offs wd 40 (by simp)
  have hk : WP isa (.block (finish wd)) s fun s' =>
      s'.gpr .r3 = s.gpr .r29 ∧ s'.gpr .r4 = s.gpr .r3 ∧ s'.lr = s₀.lr ∧ s'.gpr .r27 = s₀.gpr .r27 ∧
      s'.gpr .r28 = s₀.gpr .r28 ∧ s'.gpr .r29 = s₀.gpr .r29 ∧ s'.gpr .r30 = s₀.gpr .r30 ∧
      s'.gpr .r31 = s₀.gpr .r31 ∧
      (∀ r ∈ preserved, r ≠ .r27 → r ≠ .r28 → r ≠ .r29 → r ≠ .r30 → r ≠ .r31 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.sp = s.sp := by
    prun [finish, e.r31, i0, i1, i2, i3, i4, i5, a1, a2, a3, a4, a5, a6, e.s27, e.s28, e.s29, e.s30, e.s31, e.slr]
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

theorem correct {s₀ : State} (hp : Pre wd s₀) :
    WP isa (samplePairOf wd F.nb (.call F.name F.code)) s₀ (Done F s₀) :=
  WP.seq (WP.mono (enter_ok hp) fun _ h₁ =>
    WP.seq (WP.mono (xof_ok hp F.nb_pos F.nb_le h₁) fun _ h₂ =>
      WP.seq (WP.mono (streams_ok F hp h₂) fun _ h₃ => finish_ok F hp h₃)))

/-- The function's contract with the sampler `F`: what `F` says of each
seed, its results in `r3` and `r4`. -/
def kPairOf : Contract isa := mkK (Pre wd)
  (fun s₀ s => F.R (B wd s₀ 0) (s.gpr .r3) ∧ F.R (B wd s₀ 1) (s.gpr .r4) ∧ F.P (B wd s₀ 0) s.mem (O0 s₀) ∧
    F.P (B wd s₀ 1) s.mem (O1 s₀))
  (fun a b => regsEq [.r3, .r4, .r5, .r6] a b ∧ B wd a 0 = B wd b 0 ∧ B wd a 1 = B wd b 1)

theorem kPairOf_ok : ∀ s, (kPairOf F).pre s →
    ∃ t s', Exec isa (samplePairOf wd F.nb (.call F.name F.code)) s t s' ∧ abiPreserved s s' ∧
      (kPairOf F).post s s' :=
  mkK_ok fun _ hp => WP.mono (correct F hp) fun _ h => ⟨h.pres, h.sp, h.lr, h.r3, h.r4, h.a0, h.a1⟩

end

/-- `vg_mlkem_sample_ntt_x2`'s contract: `SampleNTT` of each seed, bounded
by 280 iterations as `vg_mlkem_sample_ntt`'s, whether each finished in
`r3` and `r4`. -/
def kPair : Contract isa := mkK (Pre false)
  (fun s₀ s => s.gpr .r3 = (if (sampleNTT 280 (B false s₀ 0)).isSome then 1 else 0) ∧
    s.gpr .r4 = (if (sampleNTT 280 (B false s₀ 1)).isSome then 1 else 0) ∧
    (∀ a, sampleNTT 280 (B false s₀ 0) = some a → PolyIs s.mem (O0 s₀) a) ∧
    (∀ a, sampleNTT 280 (B false s₀ 1) = some a → PolyIs s.mem (O1 s₀) a))
  (fun a b => regsEq [.r3, .r4, .r5, .r6] a b ∧ B false a 0 = B false b 0 ∧ B false a 1 = B false b 1)

theorem kPair_ok : ∀ s, kPair.pre s → ∃ t s', Exec isa samplePair s t s' ∧ abiPreserved s s' ∧ kPair.post s s' :=
  kPairOf_ok mlkemFrom

theorem pair_sdepth : sdepth samplePair ≤ 48 := by lit_decide

end VG.Proof.MlKem.PPC64LE.Pair
