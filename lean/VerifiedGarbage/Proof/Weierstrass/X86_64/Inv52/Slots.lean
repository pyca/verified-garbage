module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52
public import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.X86_64.Avx

/-!
# The P-384 IFMA inversion on x86-64: the frame's slots

The frame `[rdi, rdi + FRAME)` is writable (`FrameOk`); a slot `fr o` of it
is at `rdi + o` (`ea_fr`), loads and stores there do not fault
(`load64_fr`, `store64_fr`, …), and a read of one slot after a store to
another, apart, is the read before it (`sl_write`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-- The frame is writable: in a writable region, and does not wrap around within it. -/
def FrameOk (s : State) : Prop := ∃ r ∈ s.wr, r.Contains (s.gpr .rdi) FRAME ∧
  (s.gpr .rdi - r.base).toNat + FRAME ≤ 2 ^ 64

/-- Slot `o`, `n` bits. -/
def sl (m : Mem) (sp : Addr) (o n : Nat) : BitVec n := m.readW (sp + BitVec.ofNat 64 o) n

theorem ea_fr (s : State) (o : Nat) : s.ea (fr o) = s.gpr .rdi + BitVec.ofNat 64 o := by
  simp only [State.ea, fr, BitVec.ofInt_natCast]

theorem fr_wr {s : State} (h : FrameOk s) {o k : Nat} (hk : o + k ≤ FRAME) (hk0 : 0 < k := by decide) :
    InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 o) k := by
  obtain ⟨r, hr, hc, hl⟩ := h
  refine ⟨r, hr, ?_⟩
  unfold Region.Contains at hc ⊢
  rw [show s.gpr .rdi + BitVec.ofNat 64 o - r.base = (s.gpr .rdi - r.base) + BitVec.ofNat 64 o by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o),
      ← BitVec.add_assoc], BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [FRAME] at hk hc hl
  rw [Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem fr_rw {s : State} (h : FrameOk s) {o k : Nat} (hk : o + k ≤ FRAME) (hk0 : 0 < k := by decide) :
    InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 o) k := by
  obtain ⟨r, hr, hc⟩ := fr_wr h hk hk0
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem load64_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 8 ≤ FRAME) :
    s.load64 (s.ea (fr o)) = some (sl s.mem (s.gpr .rdi) o 64) := by
  rw [ea_fr]; simp only [State.load64, fr_rw h hk, ite_true, sl]

theorem load256_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 32 ≤ FRAME) :
    s.load256 (s.ea (fr o)) = some (sl s.mem (s.gpr .rdi) o 256) := by
  rw [ea_fr]; simp only [State.load256, fr_rw h hk, ite_true, sl]

theorem store64_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 8 ≤ FRAME) (v : BitVec 64) :
    s.store64 (s.ea (fr o)) v = some { s with mem := s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) v } := by
  rw [ea_fr]; simp only [State.store64, fr_wr h hk, ite_true]

theorem store256_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 32 ≤ FRAME) (v : BitVec 256) :
    s.store256 (s.ea (fr o)) v = some { s with mem := s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) v } := by
  rw [ea_fr]; simp only [State.store256, fr_wr h hk, ite_true]

/-- A read of a slot after a write to another, apart. -/
theorem sl_write (m : Mem) (sp : Addr) {w : Nat} (v : BitVec w) {d e n : Nat} (hn : n % 8 = 0)
    (hd : d + n / 8 < 2 ^ 63) (he : e + w / 8 < 2 ^ 63) (h : d + n / 8 ≤ e ∨ e + w / 8 ≤ d) :
    sl (m.writeW (sp + BitVec.ofNat 64 e) v) sp d n = sl m sp d n := by
  unfold sl
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k := ⟨n / 8, by omega⟩
  rw [show 8 * k / 8 = k by omega] at hd h
  exact readW_writeW_off m sp v hd he h

/-- A read of a slot after a write to it. -/
theorem sl_write_self (m : Mem) (sp : Addr) (o : Nat) (v : BitVec 64) :
    sl (m.writeW (sp + BitVec.ofNat 64 o) v) sp o 64 = v :=
  Mem.readW_writeW_self64 m _ v

theorem sl_write_self256 (m : Mem) (sp : Addr) (o : Nat) (v : BitVec 256) :
    sl (m.writeW (sp + BitVec.ofNat 64 o) v) sp o 256 = v := by
  unfold sl
  exact Mem.readW_writeW_self m _ 32 v (by decide)

/-- Quadword `k` of a 32-byte slot is the 8-byte slot `o + 8 k`. -/
theorem sl_quad (m : Mem) (sp : Addr) (o : Nat) {k : Nat} (hk : k < 4) :
    (sl m sp o 256).extractLsb' (64 * k) 64 = sl m sp (o + 8 * k) 64 := by
  unfold sl
  have := readW_extract m (sp + BitVec.ofNat 64 o) (k := 8 * k) (n := 8) (w := 256) (by omega)
  rw [show 8 * (8 * k) = 64 * k by omega, show 8 * 8 = 64 by rfl] at this
  rw [this, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- `t` with memory `m`: a store's state, kept as one term. -/
def setMem (t : State) (m : Mem) : State := { t with mem := m }

theorem store64_setMem (t : State) (a : Addr) (v : BitVec 64) :
    t.store64 a v = if InRegions t.wr a 8 then some (setMem t (t.mem.writeW a v)) else none := rfl
theorem store256_setMem (t : State) (a : Addr) (v : BitVec 256) :
    t.store256 a v = if InRegions t.wr a 32 then some (setMem t (t.mem.writeW a v)) else none := rfl

section
variable (t : State) (m : Mem)
theorem gpr_setMem : (setMem t m).gpr = t.gpr := rfl
theorem mem_setMem : (setMem t m).mem = m := rfl
theorem rd_setMem : (setMem t m).rd = t.rd := rfl
theorem wr_setMem : (setMem t m).wr = t.wr := rfl
theorem xmm_setMem : (setMem t m).xmm = t.xmm := rfl
theorem ymmHi_setMem : (setMem t m).ymmHi = t.ymmHi := rfl
theorem ymmH_setMem : (setMem t m).ymmH = t.ymmH := rfl
theorem kreg_setMem : (setMem t m).kreg = t.kreg := rfl
theorem cf_setMem : (setMem t m).cf = t.cf := rfl
theorem zf_setMem : (setMem t m).zf = t.zf := rfl
end

end VG.Proof.Weierstrass.X86_64.Inv52
