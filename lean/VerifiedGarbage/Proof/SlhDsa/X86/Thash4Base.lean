module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.X86.Thash4
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
public import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the SHAKE `thash4`'s proof is split in a chain of modules, so that a change rebuilds only the modules after it

/-!
# SLH-DSA on x86 (32-bit), `thash4`: where everything is

Untrusted: everything here is checked by Lean. From the entry state `s₀`
satisfying `thash4`'s precondition (`Pre`): the stack pointer in the body of
the leaf (`E1`), `work` (`WA`), lane `k` as a register holds it (`L32`) and as
an address (`LA`); what holds in the body (`Ctx`): the permissions, `esp`,
`ebx`, and the arguments in memory; and the state bytes at `work`, one at a
time (`SB`), from which the Keccak state there follows (`SB.stateAt`).
A doubleword of a row XORed into the state (`xorWord_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Spec.Sha3 (bytesAt stateAt shake256)
open VG.Proof.Sha3 (byteOf)

/-- The precondition, for the SHAKE family and outputs of `n` bytes. -/
abbrev Pre (n : Nat) : State → Prop := Thash4Pre shakeFam n 28

section
variable (s₀ : State)

/-- `esp` in the leaf's body. -/
abbrev E1 : BitVec 32 := E0 s₀ - 16
/-- `work`, as an address. -/
abbrev WA : Addr := (work s₀).setWidth 64
/-- Lane `k`, as a register holds it, and as an address. -/
abbrev L32 (k : Nat) : BitVec 32 := lanes s₀ + BitVec.ofNat 32 (k * stride s₀)
abbrev LA (k : Nat) : Addr := (lanes s₀).setWidth 64 + BitVec.ofNat 64 (k * stride s₀)
end

namespace Pre

variable {n : Nat} {s₀ : State} (hp : Pre n s₀)
include hp

theorem sp16 : 16 ≤ (E0 s₀).toNat := by have h := hp.sp; simp only [E0] at h ⊢; omega_using [h]

theorem e1_toNat : (E1 s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat hp.sp16

theorem stride_lt : stride s₀ < 2 ^ 32 := by have h := hp.lanes_fit; omega_using [h]

theorem len_lt : msgLen s₀ < 2 ^ 32 := by
  have h₁ := hp.len_le; have h₂ := hp.stride_lt; omega_using [h₁, h₂]

/-- The lane `k < 4` does not wrap. -/
theorem lane_toNat {k : Nat} (hk : k ≤ 4) : (L32 s₀ k).toNat = (lanes s₀).toNat + k * stride s₀ := by
  have h₁ := hp.lanes_fit
  have h₂ : k * stride s₀ ≤ 4 * stride s₀ := Nat.mul_le_mul_right (stride s₀) hk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k * stride s₀) (by omega_using [h₁, h₂]),
    Nat.mod_eq_of_lt (by omega_using [h₁, h₂])]

/-- An address in lane `k < 4`, as an instruction computes it. -/
theorem lane_addr {k o : Nat} (hk : k < 4) (ho : o < stride s₀) :
    addr (L32 s₀ k) o = LA s₀ k + BitVec.ofNat 64 o := by
  have := hp.lanes_fit
  have hk' : k * stride s₀ + stride s₀ ≤ 4 * stride s₀ := by
    have := Nat.mul_le_mul_right (stride s₀) (show k + 1 ≤ 4 by omega_using [hk]); rw [Nat.succ_mul] at this; exact this
  rw [addr_eq (by rw [hp.lane_toNat (by omega_using [hk])]; omega_using [hk', ho, this]),
    Proof.MlKem.X86.ea_off (by omega_using [hk', ho, this]), BitVec.add_assoc, ← BitVec.ofNat_add]

/-- An address in `work`, as an instruction computes it. -/
theorem work_addr {o : Nat} (ho : o < workLen) : addr (work s₀) o = WA s₀ + BitVec.ofNat 64 o :=
  addr_eq (by have := hp.work_fit; simp only [workLen] at ho this; omega_using [ho, this])

/-- Bytes of `work` are within it. -/
theorem work_contains {o k : Nat} (h : o + k ≤ workLen) :
    (workR s₀).Contains (WA s₀ + BitVec.ofNat 64 o) k :=
  Proof.MlKem.X86.contains_at h hp.work_fit

/-- Bytes of lane `k` are within the lanes. -/
theorem lane_contains {k o m : Nat} (hk : k < 4) (h : o + m ≤ stride s₀) :
    (lanesR s₀).Contains (LA s₀ k + BitVec.ofNat 64 o) m := by
  have hk' : k * stride s₀ + stride s₀ ≤ 4 * stride s₀ := by
    have := Nat.mul_le_mul_right (stride s₀) (show k + 1 ≤ 4 by omega_using [hk]); rw [Nat.succ_mul] at this; exact this
  rw [LA, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Proof.MlKem.X86.contains_at (by omega_using [hk', h]) (Nat.le_of_lt hp.lanes_fit)

/-- The leaf's frame is apart from the lanes, `work` and the arguments. -/
theorem frame_lanes : (frameR s₀).Disjoint (lanesR s₀) :=
  hp.stk_lanes.sub_left (below_sub (by decide) (by omega_using [hp.sp]))
theorem frame_work : (frameR s₀).Disjoint (workR s₀) :=
  hp.stk_work.sub_left (below_sub (by decide) (by omega_using [hp.sp]))
theorem frame_ks : (frameR s₀).Disjoint (ksR s₀) :=
  hp.stk_ks.sub_left (below_sub (by decide) (by omega_using [hp.sp]))
theorem frame_args : (frameR s₀).Disjoint (argsR s₀ 4) :=
  hp.stk_args.sub_left (below_sub (by decide) (by omega_using [hp.sp]))

end Pre

/-! ## In the leaf's body -/

/-- What holds in the body of the leaf: the permissions, `esp`, `ebx`, and
the arguments in memory. -/
structure Ctx (s₀ s : State) : Prop where
  rd : s.rd = (P0 s₀).rd
  wr : s.wr = (P0 s₀).wr
  esp : s.gpr .esp = E1 s₀
  ebx : s.gpr .ebx = work s₀
  args : ∀ i < 4, s.mem.readW (argAddr s₀ i) 32 = arg s₀ i

namespace Ctx

variable {n : Nat} {s₀ s s' : State}

/-- Code that writes only registers but `esp` and `ebx`. -/
theorem regs (hc : Ctx s₀ s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hm : s'.mem = s.mem)
    (hsp : s'.gpr .esp = s.gpr .esp) (hbx : s'.gpr .ebx = s.gpr .ebx) : Ctx s₀ s' :=
  ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.esp, hbx.trans hc.ebx, fun i hi => by rw [hm]; exact hc.args i hi⟩

/-- Code that writes memory only in regions apart from the arguments. -/
theorem mem (hp : Pre n s₀) (hc : Ctx s₀ s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hsp : s'.gpr .esp = s.gpr .esp) (hbx : s'.gpr .ebx = s.gpr .ebx) {rs : List Region}
    (hf : Frame rs s.mem s'.mem) (hrs : ∀ r ∈ rs, (argsR s₀ 4).Disjoint r) : Ctx s₀ s' :=
  ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.esp, hbx.trans hc.ebx, fun i hi => by
    rw [hf.readW (Proof.MlKem.X86.arg_contains hi (by have := hp.sp'; omega_using [this])) (fun r hr => hrs r hr)
      (by decide)]
    exact hc.args i hi⟩

/-- An argument, as the body reads it. -/
theorem argIn (hp : Pre n s₀) (hc : Ctx s₀ s) {i : Nat} (hi : i < 4) :
    InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) (20 + 4 * i)) 4 := by
  rw [hc.esp, show addr (E1 s₀) (20 + 4 * i) = argAddr s₀ i from by
    have := P0_argAddr' s₀ i; rw [P0_esp] at this; exact this, hc.rd, hc.wr]
  by_cases h3 : i < 3
  · exact Proof.MlKem.X86.P0_argIn h3 (by have := hp.sp'; simp only [E0]; omega_using [this]) (by simp [hp.rd])
  · obtain rfl : i = 3 := by omega_using [hi, h3]
    refine ⟨kargR s₀, ?_, by simp [Region.Contains]⟩
    rw [pushed_rd, hp.rd]; simp
where
  P0_argAddr' (s₀ : State) (i : Nat) : addr ((P0 s₀).gpr .esp) (20 + 4 * i) = argAddr s₀ i :=
    Proof.MlKem.X86.P0_argAddr s₀ i

theorem argV (hc : Ctx s₀ s) (i : Nat) (hi : i < 4) :
    s.mem.readW (addr (s.gpr .esp) (20 + 4 * i)) 32 = arg s₀ i := by
  rw [hc.esp, show addr (E1 s₀) (20 + 4 * i) = argAddr s₀ i from by
    have := Proof.MlKem.X86.P0_argAddr s₀ i; rw [P0_esp] at this; exact this]
  exact hc.args i hi

end Ctx

/-- The entry's push leads to the body's context. -/
theorem ctx_P0 {n : Nat} {s₀ : State} (hp : Pre n s₀) : Ctx s₀ (P0 s₀) :=
  ⟨rfl, rfl, P0_esp s₀, by rw [pushed_gpr _ _ (by decide)], fun i hi =>
    Proof.MlKem.X86.P0_arg hp.sp16 hi (by have := hp.sp'; omega_using [this]) (by
      have e : (⟨(E0 s₀).setWidth 64 - 16#64, 16⟩ : Region) = frameR s₀ := by
        simp only [frameR, below]; rw [Taint.sub_setWidth hp.sp16]
      rw [e]; exact hp.frame_args)⟩

/-! ## The state, byte by byte -/

/-- The 200 bytes at `W` are those of the Keccak state `A`. -/
def SB (m : Mem) (W : Addr) (A : Spec.Sha3.State) : Prop :=
  ∀ j < 200, m (W + BitVec.ofNat 64 j) = byteOf A j

theorem SB.stateAt {m : Mem} {W : Addr} {A : Spec.Sha3.State} (h : SB m W A) : Spec.Sha3.stateAt m W = A :=
  Proof.Sha3.ext_bytes fun j hj => by rw [Proof.Sha3.byteOf_stateAt m W hj, h j hj]

theorem SB.of_stateAt {m : Mem} {W : Addr} {A : Spec.Sha3.State} (h : Spec.Sha3.stateAt m W = A) : SB m W A :=
  fun j hj => by rw [← Proof.Sha3.byteOf_stateAt m W hj, h]

/-- Byte `i < 4` of a doubleword store. -/
theorem writeW_byte (m : Mem) (a : Addr) (v : BitVec 32) {i : Nat} (hi : i < 4) :
    m.writeW a v (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  rw [Mem.readW_byte (m.writeW a v) a hi, Mem.readW_writeW_self32]

/-- A byte outside a doubleword store. -/
theorem writeW_out (m : Mem) (a : Addr) (v : BitVec 32) {x : Addr} (hx : ¬ (x - a).toNat < 4) :
    m.writeW a v x = m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv]
  exact ite_eq_right hx

theorem extractLsb'_xor (a b : BitVec 32) (i : Nat) :
    (a ^^^ b).extractLsb' (8 * i) 8 = a.extractLsb' (8 * i) 8 ^^^ b.extractLsb' (8 * i) 8 := by
  ext j hj
  simp [BitVec.getElem_extractLsb']

/-- The bytes of `m.writeW a (m.readW p 32 ^^^ m.readW a 32)`: within the
doubleword at `a`, those at `p` XORed in; outside, as they were. -/
theorem xorWord_byte (m : Mem) (a p : Addr) (x : Addr) :
    m.writeW a (m.readW p 32 ^^^ m.readW a 32) x =
      if (x - a).toNat < 4 then m (p + (x - a)) ^^^ m x else m x := by
  by_cases h : (x - a).toNat < 4
  · rw [ite_eq_left h]
    have ex : x = a + BitVec.ofNat 64 (x - a).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; grind
    rw [ex, writeW_byte _ _ _ h, extractLsb'_xor, ← Mem.readW_byte m p h, ← Mem.readW_byte m a h]
    congr 2
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; grind
  · rw [ite_eq_right h, writeW_out _ _ _ h]

end VG.Proof.SlhDsa.X86.Thash4
