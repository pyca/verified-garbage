module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Proof.MlDsa.SmallContract
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlDsa.SmallBits
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
import VerifiedGarbage.Proof.Blowfish.AArch64.Lanes
import VerifiedGarbage.Proof.MlKem.AArch64.Cbd16.Lanes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.Const64
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.MlDsa.Round.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.W1
import VerifiedGarbage.Proof.Framework.RelSplit
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Small
meta import VerifiedGarbage.Proof.MlDsa.SmallContract
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
meta import VerifiedGarbage.Proof.MlKem.AArch64.Vec
meta import VerifiedGarbage.Proof.MlDsa.SmallBits
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
meta import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
meta import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.MlDsa.Round.Mem
meta import VerifiedGarbage.Proof.Framework.RelSplit

/-!
# ML-DSA on AArch64: multiplying by the challenge without the NTT

`vg_mldsa_sum_windows{2,4}`, `vg_mldsa_windows` and `vg_mldsa_small_table{2,4}`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Small

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Optimized.Small
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith (pR wp_countdown)
open VG.Proof.MlKem.AArch64 (Keep VChg wp_vop WP.cons vhalf_read_toNat)
open VG.Proof.MlKem.AArch64.Ntt16 (vhalf_map2 vhalf_perm_h8 vword_zip_zero vhalf_vword)
open VG.Proof.MlDsa (pairMax pairVal coeffAt winByte sumNat nib nibSum halfAt stepWins PairPre)

/-! ## Code on general-purpose registers -/

/-- Only the registers `rs` change. -/
structure Gp (rs : List Reg) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  v : s'.v = s.v

theorem Gp.trans {rs rs' : List Reg} {s₁ s₂ s₃ : State} (h₁ : Gp rs s₁ s₂) (h₂ : Gp rs' s₂ s₃) : Gp (rs ++ rs') s₁ s₃ :=
  ⟨fun r hr => by rw [List.mem_append, not_or] at hr; rw [h₂.gpr r hr.2, h₁.gpr r hr.1],
    h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.sp.trans h₁.sp, h₂.v.trans h₁.v⟩

theorem Gp.mono {rs rs' : List Reg} {s s' : State} (h : Gp rs s s') (hs : ∀ r ∈ rs, r ∈ rs' := by decide) : Gp rs' s s' :=
  ⟨fun r hr => h.gpr r fun h' => hr (hs r h'), h.mem, h.rd, h.wr, h.sp, h.v⟩

theorem Gp.get {rs : List Reg} {s s' : State} (h : Gp rs s s') (r : Reg) (hr : r ∉ rs := by decide) : s'.gpr r = s.gpr r := h.gpr r hr

theorem Gp.write (s : State) (d : Reg) (v : BitVec 64) : Gp [d] s (s.write .x d v) :=
  ⟨fun r hr => by rw [List.mem_singleton] at hr; exact RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl, rfl, rfl⟩

/-- `Gp` of a state that `arun` left. -/
macro "gpd" : tactic => `(tactic| (
  refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]))

/-- Only the registers `rs` and `vs` change. -/
structure Gv (rs : List Reg) (vs : List VReg) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  v : ∀ r, r ∉ vs → s'.v r = s.v r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

theorem Gp.gv {rs : List Reg} {s s' : State} (h : Gp rs s s') : Gv rs [] s s' :=
  ⟨h.gpr, fun _ _ => by rw [h.v], h.mem, h.rd, h.wr, h.sp⟩

theorem chgGv {vs : List VReg} {s s' : State} (h : VChg vs s s') : Gv [] vs s s' :=
  ⟨fun _ _ => by rw [h.gpr], h.v, h.mem, h.rd, h.wr, h.sp⟩

namespace Gv
variable {rs rs' : List Reg} {vs vs' : List VReg} {s₁ s₂ s₃ : State}

theorem trans (h₁ : Gv rs vs s₁ s₂) (h₂ : Gv rs' vs' s₂ s₃) : Gv (rs ++ rs') (vs ++ vs') s₁ s₃ :=
  ⟨fun r hr => by rw [List.mem_append, not_or] at hr; rw [h₂.gpr r hr.2, h₁.gpr r hr.1],
    fun r hr => by rw [List.mem_append, not_or] at hr; rw [h₂.v r hr.2, h₁.v r hr.1],
    h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.sp.trans h₁.sp⟩

theorem mono (h : Gv rs vs s₁ s₂) (hr : ∀ r ∈ rs, r ∈ rs' := by decide) (hv : ∀ r ∈ vs, r ∈ vs' := by decide) : Gv rs' vs' s₁ s₂ :=
  ⟨fun r h' => h.gpr r fun h'' => h' (hr r h''), fun r h' => h.v r fun h'' => h' (hv r h''), h.mem, h.rd, h.wr, h.sp⟩

theorem get (h : Gv rs vs s₁ s₂) (r : Reg) (hr : r ∉ rs := by decide) : s₂.gpr r = s₁.gpr r := h.gpr r hr

theorem getV (h : Gv rs vs s₁ s₂) (r : VReg) (hr : r ∉ vs := by decide) : s₂.v r = s₁.v r := h.v r hr

end Gv

/-! ## Vectors -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A load of two vectors. -/
theorem wp_ldpq {t1 t2 : VReg} {n : Reg} {off : Nat} {a : Addr} (ht : t1 ≠ t2 ∧ off % 16 = 0 ∧ off ≤ 1008)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (h : InRegions (s.rd ++ s.wr) a 16) (h' : InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 16) 16)
    (k : ∀ s', VChg [t1, t2] s s' → s'.v t1 = s.mem.read a 16 → s'.v t2 = s.mem.read (a + BitVec.ofNat 64 16) 16 → WP isa (.block is) s' Q) :
    WP isa (.block (.ldpq t1 t2 n off :: is)) s Q := by
  refine WP.cons (s' := (s.setV t1 (s.mem.read a 16)).setV t2 (s.mem.read (a + BitVec.ofNat 64 16) 16))
    (by
      have h' : InRegions (s.rd ++ s.wr) (a + 16) 16 := h'
      simp only [exec, ht, ne_eq, not_false_eq_true, and_self, ite_true, ha, State.load, h, h', Option.map_some, Option.bind_some]; rfl)
    (k _ ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [State.setV, hr, ite_false]
  · simp only [State.setV, ht.1, ite_true, ite_false]
  · simp only [State.setV, ite_true]

/-- A store of two vectors. -/
theorem wp_stpq {t1 t2 : VReg} {n : Reg} {off : Nat} {a : Addr} (ho : off % 16 = 0 ∧ off ≤ 1008)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (h : InRegions s.wr a 16) (h' : InRegions s.wr (a + BitVec.ofNat 64 16) 16)
    (k : ∀ s', MlKem.AArch64.VMem s s' ((s.mem.write a 16 (s.v t1)).write (a + BitVec.ofNat 64 16) 16 (s.v t2)) → WP isa (.block is) s' Q) :
    WP isa (.block (.stpq t1 t2 n off :: is)) s Q := by
  refine WP.cons (s' := { s with mem := (s.mem.write a 16 (s.v t1)).write (a + BitVec.ofNat 64 16) 16 (s.v t2) })
    (by
      have h' : InRegions s.wr (a + 16) 16 := h'
      simp only [exec, ho, and_self, ite_true, ha, State.store, h, h', Option.bind_some]; rfl)
    (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

end

theorem vbyte_map2 (f : (w : Nat) → BitVec w → BitVec w → BitVec w) (x y : BitVec 128) {e : Nat} (he : e < 16) :
    vbyte (VArr.b16.map2 f x y) e = f 8 (vbyte x e) (vbyte y e) := by
  simp only [VArr.map2]
  rw [vbyte_ofVBytes _ he]

theorem vbyte_read (m : Mem) (a : Addr) {e : Nat} (he : e < 16) : vbyte (m.read a 16) e = m (a + BitVec.ofNat 64 e) := by
  rw [vbyte, Mem.extractLsb'_read m a he]

theorem vhalf_zero {w : Nat} : vhalf (0 : BitVec 128) w = 0 := by simp [vhalf]

theorem vbyte_zero {w : Nat} : vbyte (0 : BitVec 128) w = 0 := by simp [vbyte]

theorem nib_le (i b : Nat) (hb : b < 256) : nib i b ≤ 15 := by unfold nib; split <;> omega_using [hb]

theorem nibs (b : Nat) : b = nib 0 b + 16 * nib 1 b := by
  show b = b % 16 + 16 * (b / 16); omega_using []


theorem cases4 {k : Nat} (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega_using [h]
theorem cases2 {k : Nat} (h : k < 2) : k = 0 ∨ k = 1 := by omega_using [h]

/-- Bytes added to halfwords. -/
theorem uaddw_val (hi : Bool) {t b : BitVec 128} {X Y : Nat → Nat} (ht : ∀ w < 8, (vhalf t w).toNat = X w) (hb : ∀ e < 16, (vbyte b e).toNat = Y e)
    (hX : ∀ w < 8, X w ≤ 32768) {w : Nat} (hw : w < 8) :
    (vhalf (ofVHalves fun e => vhalf t e + (vbyte b ((if hi then 8 else 0) + e)).setWidth 16) w).toNat = X w + Y ((if hi then 8 else 0) + w) := by
  have h16 : (if hi then 8 else 0) + w < 16 := by split <;> omega_using [hw]
  have := hX w hw
  have := (vbyte b ((if hi then 8 else 0) + w)).isLt
  rw [VG.Proof.MlKem.AArch64.Ntt16.vhalf_ofVHalves _ hw, BitVec.toNat_add, BitVec.toNat_setWidth, ht w hw, ← hb _ h16]
  omega

/-! ## Registers -/

/-- The registers of the sums of polynomial `i`. -/
abbrev rTs (i : Nat) : List VReg := [rT i 0, rT i 1, rT i 2, rT i 3, rT i 4, rT i 5, rT i 6, rT i 7]

theorem rT_ne : ∀ i < 2, ∀ k < 8, ∀ l < 8, k ≠ l → rT i k ≠ rT i l := by decide
theorem rT_mem : ∀ i < 2, ∀ k < 8, rT i k ∈ rTs i := by decide
theorem rT_not1 : ∀ k < 8, rT 0 k ∉ rTs 1 := by decide
theorem rGH_not : ∀ k < 4, rG k ∉ rTs 1 ∧ rH k ∉ rTs 1 ∧ rG k ∉ rTs 0 ∧ rH k ∉ rTs 0 := by decide
theorem regs_GHL : ∀ k < 4, rG k ≠ rH k ∧ rL k ≠ rG k ∧ rL k ≠ rH k := by decide
theorem regs_GH : ∀ k < 4, ∀ l < 4, k = l ∨ (rG l ∉ [rG k, rH k] ∧ rH l ∉ [rG k, rH k] ∧ rL l ∉ [rG k, rH k]) := by decide
theorem regs_GH8 : ∀ k < 4, rG k ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] ∧ rH k ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] := by decide

/-! ## Memory -/

theorem read_write_eq (m : Mem) (a : Addr) {n : Nat} (hn : n < 2 ^ 64) (v : BitVec (8 * n)) : (m.write a n v).read a n = v :=
  Mem.read_eq_of_bytes fun i hi => by
    simp only [Mem.write, Mem.sub_ofNat_toNat a (show i < 2 ^ 64 by omega_using [hi, hn]), hi, ite_true]

theorem ad16 (a : Addr) (k : Nat) : a + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 (16 * (k + 1)) := by
  rw [Offset.add_add, Nat.mul_succ]

/-- The halfwords of 16 bytes. -/
abbrev Hw (X : Nat → Nat) (c0 k : Nat) (x : BitVec 128) : Prop := ∀ w < 8, (vhalf x w).toNat = X (c0 + (8 * k + w))

/-- The halfwords of `rT i k`. -/
def Wo (X : Nat → Nat) (c0 i k : Nat) (s : State) : Prop := Hw X c0 k (s.v (rT i k))

/-- The halfwords of 128 bytes at `a`. -/
def Sg (X : Nat → Nat) (c0 : Nat) (a : Addr) (m : Mem) : Prop := ∀ k < 8, Hw X c0 k (m.read (a + BitVec.ofNat 64 (16 * k)) 16)

theorem Wo.keep {X : Nat → Nat} {c0 i k : Nat} {s s' : State} (h : Wo X c0 i k s) (hv : s'.v (rT i k) = s.v (rT i k)) : Wo X c0 i k s' :=
  fun w hw => by rw [hv]; exact h w hw

theorem Wo.congr {X Y : Nat → Nat} {c0 i k : Nat} {s : State} (h : Wo X c0 i k s) (e : ∀ w < 8, X (c0 + (8 * k + w)) = Y (c0 + (8 * k + w))) :
    Wo Y c0 i k s := fun w hw => (h w hw).trans (e w hw)

/-- 128 bytes at `a` to the sums of polynomial `i`. -/
theorem ld8_ok {i : Nat} (hi : i < 2) {p : Reg} {a : Addr} {X : Nat → Nat} {c0 : Nat} {s : State} (ha : s.gpr p = a)
    (hin : ∀ k < 8, InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 (16 * k)) 16) (hx : Sg X c0 a s.mem) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).map fun j => Instr.ldpq (rT i (2 * j)) (rT i (2 * j + 1)) p (32 * j))) s fun s' =>
      (∀ k < 2 * m, Wo X c0 i k s') ∧ VChg (rTs i) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), VChg.refl _ _⟩
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, WP.block_append_iff]
    refine WP.mono (ld8_ok hi ha hin hx m (by omega_using [hm])) fun s1 ⟨w1, c1⟩ => ?_
    have i0 := hin (2 * m) (by omega_using [hm])
    have i1 := hin (2 * m + 1) (by omega_using [hm])
    rw [← ad16] at i1
    rw [← c1.rd, ← c1.wr] at i0 i1
    refine wp_ldpq (a := a + BitVec.ofNat 64 (16 * (2 * m))) ⟨rT_ne i hi _ (by omega_using [hm]) _ (by omega_using [hm]) (by omega_using []),
      by omega_using [], by omega_using [hm]⟩ (by rw [c1.gpr, ha]; exact congrArg (a + BitVec.ofNat 64 ·) (by omega_using [])) i0 i1
      fun s2 c2 v1 v2 => WP.block_nil ⟨fun k hk => ?_, (c1.trans c2).mono fun r hr => ?_⟩
    · by_cases e : k < 2 * m
      · exact (w1 k e).keep (c2.v _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨rT_ne i hi _ (by omega_using [e, hm]) _ (by omega_using [hm]) (by omega_using [e]),
            rT_ne i hi _ (by omega_using [e, hm]) _ (by omega_using [hm]) (by omega_using [e])⟩))
      · rcases (show k = 2 * m ∨ k = 2 * m + 1 by omega_using [e, hk]) with rfl | rfl
        · intro w hw; rw [v1, c1.mem]; exact hx _ (by omega_using [hm]) w hw
        · intro w hw; rw [v2, c1.mem, ad16]; exact hx _ (by omega_using [hm]) w hw
    · rcases List.mem_append.mp hr with h | h
      · exact h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact rT_mem i hi _ (by omega_using [hm])
        · exact rT_mem i hi _ (by omega_using [hm])

/-- What a store of the sums of polynomial `i` to `a` changes. -/
structure St8 (a : Addr) (X : Nat → Nat) (c0 m : Nat) (s s' : State) : Prop where
  hw : ∀ k < 2 * m, Hw X c0 k (s'.mem.read (a + BitVec.ofNat 64 (16 * k)) 16)
  fr : Frame [⟨a, 128⟩] s.mem s'.mem
  gpr : s'.gpr = s.gpr
  v : s'.v = s.v
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

/-- The sums of polynomial `i` to 128 bytes at `a`. -/
theorem st8_ok {i : Nat} (hi : i < 2) {p : Reg} {a : Addr} {X : Nat → Nat} {c0 : Nat} {s : State} (ha : s.gpr p = a)
    (hout : ∀ k < 8, InRegions s.wr (a + BitVec.ofNat 64 (16 * k)) 16) (hw : ∀ k < 8, Wo X c0 i k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).map fun j => Instr.stpq (rT i (2 * j)) (rT i (2 * j + 1)) p (32 * j))) s (St8 a X c0 m s)
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _, rfl, rfl, rfl, rfl, rfl⟩
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, WP.block_append_iff]
    refine WP.mono (st8_ok hi ha hout hw m (by omega_using [hm])) fun s1 p1 => ?_
    have i0 := hout (2 * m) (by omega_using [hm])
    have i1 := hout (2 * m + 1) (by omega_using [hm])
    rw [← ad16] at i1
    rw [← p1.wr] at i0 i1
    refine wp_stpq (a := a + BitVec.ofNat 64 (16 * (2 * m))) ⟨by omega_using [], by omega_using [hm]⟩
      (by rw [p1.gpr, ha]; exact congrArg (a + BitVec.ofNat 64 ·) (by omega_using [])) i0 i1 fun s2 h2 => WP.block_nil ?_
    rw [ad16] at h2
    have sep {k l : Nat} (hk : k < 8) (hl : l < 8) (h : k ≠ l) : Mem.Sep (a + BitVec.ofNat 64 (16 * k)) 16 (a + BitVec.ofNat 64 (16 * l)) 16 :=
      Offset.sep a (by omega_using [h]) (by omega_using [hk]) (by omega_using [hl])
    refine ⟨fun k hk => ?_, ?_, h2.gpr.trans p1.gpr, h2.v.trans p1.v, h2.rd.trans p1.rd, h2.wr.trans p1.wr, h2.sp.trans p1.sp⟩
    · rw [h2.mem]
      by_cases e : k < 2 * m
      · rw [Mem.read_write_sep (sep (by omega_using [e, hm]) (by omega_using [hm]) (by omega_using [e])) (by decide),
          Mem.read_write_sep (sep (by omega_using [e, hm]) (by omega_using [hm]) (by omega_using [e])) (by decide)]
        exact p1.hw k e
      · rcases (show k = 2 * m ∨ k = 2 * m + 1 by omega_using [e, hk]) with rfl | rfl
        · rw [Mem.read_write_sep (sep (by omega_using [hm]) (by omega_using [hm]) (by omega_using [])) (by decide), read_write_eq _ _ (by decide),
            p1.v]
          exact hw _ (by omega_using [hm])
        · rw [read_write_eq _ _ (by decide), p1.v]
          exact hw _ (by omega_using [hm])
    · rw [h2.mem]
      have c (k : Nat) (hk : k < 8) : (⟨a, 128⟩ : Region).Contains (a + BitVec.ofNat 64 (16 * k)) 16 :=
        Offset.contains_base a (by omega_using [hk]) (by omega_using [hk])
      exact (p1.fr.write (List.mem_singleton_self _) _ (c _ (by omega_using [hm]))).write (List.mem_singleton_self _) _ (c _ (by omega_using [hm]))

/-! ## The bytes and the sums -/

/-- The bytes of registers `k`: the sums `A` of lower halves, plus 16 times those `B` of upper ones, and `B`. -/
def Ba (A B : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ e < 16,
  (vbyte (s.v (rG k)) e).toNat = (A (c0 + (16 * k + e)) + 16 * B (c0 + (16 * k + e))) % 256 ∧ (vbyte (s.v (rH k)) e).toNat = B (c0 + (16 * k + e))

theorem Ba.keep {A B : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Ba A B c0 k s) (hv : s'.v (rG k) = s.v (rG k) ∧ s'.v (rH k) = s.v (rH k)) :
    Ba A B c0 k s' := fun w hw => by rw [hv.1, hv.2]; exact h w hw

/-- The bytes `C + 16 D` of a step in `rL k` added to registers `k`. -/
theorem add_one {A B C D : Nat → Nat} {c0 k : Nat} (hk : k < 4) (hC : ∀ j < 256, C j ≤ 15) (hD : ∀ j < 256, B j + D j ≤ 255)
    (hc0 : c0 + 64 ≤ 256) {s : State} (hs : Ba A B c0 k s)
    (hl : ∀ e < 16, (vbyte (s.v (rL k)) e).toNat = C (c0 + (16 * k + e)) + 16 * D (c0 + (16 * k + e))) :
    WP isa (.block [.vop (.add .b16 (rG k) (rG k) (rL k)), .vop (.shift .usra .b16 (rH k) (rL k) 4)]) s fun s' =>
      Ba (fun j => A j + C j) (fun j => B j + D j) c0 k s' ∧ VChg [rG k, rH k] s s' := by
  obtain ⟨n1, n2, n3⟩ := regs_GHL k hk
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => WP.block_nil ⟨fun e he => ?_, h1.chg.trans h2.chg⟩
  have g : s2.v (rG k) = VArr.b16.map2 (fun _ a b => a + b) (s.v (rG k)) (s.v (rL k)) := (h2.get _ n1).trans h1.v
  have hh : s2.v (rH k) = VArr.b16.map2 (fun w x y => VShiftOp.usra.eval 4 w x y) (s.v (rH k)) (s.v (rL k)) := by
    rw [h2.v, h1.get _ (Ne.symm n1), h1.get _ n2]
  obtain ⟨b1, b2⟩ := hs e he
  have l := hl e he
  have c := hC (c0 + (16 * k + e)) (by omega_using [hk, he, hc0])
  have d := hD (c0 + (16 * k + e)) (by omega_using [hk, he, hc0])
  rw [g, hh, vbyte_map2 _ _ _ he, vbyte_map2 _ _ _ he]
  show (vbyte (s.v (rG k)) e + vbyte (s.v (rL k)) e).toNat = _ ∧ (vbyte (s.v (rH k)) e + vbyte (s.v (rL k)) e >>> 4).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, b1, b2, l]
  dsimp only
  constructor <;> omega_using [c, d]

/-- The bytes `C + 16 D` of a step in `rL` added. -/
theorem adds_ok {A B C D : Nat → Nat} {c0 : Nat} (hC : ∀ j < 256, C j ≤ 15) (hD : ∀ j < 256, B j + D j ≤ 255) (hc0 : c0 + 64 ≤ 256)
    {s : State} (hs : ∀ k < 4, Ba A B c0 k s)
    (hl : ∀ k < 4, ∀ e < 16, (vbyte (s.v (rL k)) e).toNat = C (c0 + (16 * k + e)) + 16 * D (c0 + (16 * k + e))) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun k => [.vop (.add .b16 (rG k) (rG k) (rL k)), .vop (.shift .usra .b16 (rH k) (rL k) 4)])) s fun s' =>
      (∀ k < m, Ba (fun j => A j + C j) (fun j => B j + D j) c0 k s') ∧
      (∀ k < 4, m ≤ k → s'.v (rG k) = s.v (rG k) ∧ s'.v (rH k) = s.v (rH k) ∧ s'.v (rL k) = s.v (rL k)) ∧
      VChg [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => ⟨rfl, rfl, rfl⟩, VChg.refl _ _⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (adds_ok hC hD hc0 hs hl m (by omega_using [hm])) fun s1 ⟨b1, k1, c1⟩ => ?_
    obtain ⟨g1, h1', l1⟩ := k1 m (by omega_using [hm]) (Nat.le_refl m)
    refine WP.mono (add_one (by omega_using [hm]) hC hD hc0 ((hs m (by omega_using [hm])).keep ⟨g1, h1'⟩)
      (by rw [l1]; exact hl m (by omega_using [hm]))) fun s2 ⟨b2, c2⟩ => ⟨fun k hk => ?_, fun k hk hmk => ?_, (c1.trans c2).mono fun r hr => ?_⟩
    · by_cases e : k = m
      · subst e; exact b2
      · obtain ⟨r1, r2, -⟩ := (regs_GH m (by omega_using [hm]) k (by omega_using [hk, hm])).resolve_left (Ne.symm e)
        exact (b1 k (by omega_using [hk, e])).keep ⟨c2.v _ r1, c2.v _ r2⟩
    · obtain ⟨r1, r2, r3⟩ := (regs_GH m (by omega_using [hm]) k hk).resolve_left (by omega_using [hmk])
      obtain ⟨e1, e2, e3⟩ := k1 k hk (by omega_using [hmk])
      exact ⟨(c2.v _ r1).trans e1, (c2.v _ r2).trans e2, (c2.v _ r3).trans e3⟩
    · rcases List.mem_append.mp hr with h | h
      · exact h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact (regs_GH8 m (by omega_using [hm])).1
        · exact (regs_GH8 m (by omega_using [hm])).2

/-- The registers `flush k` changes. -/
abbrev flV (k : Nat) : List VReg := [rT 1 (2 * k), rT 1 (2 * k + 1), rH k, rG k, rT 0 (2 * k), rT 0 (2 * k + 1)]

theorem flRegsA : ∀ k < 4,
    rT 1 (2 * k) ≠ rT 0 (2 * k + 1) ∧ rT 1 (2 * k) ≠ rT 0 (2 * k) ∧ rT 1 (2 * k) ≠ rG k ∧ rT 1 (2 * k) ≠ rH k ∧ rT 1 (2 * k) ≠ rT 1 (2 * k + 1) ∧
    rT 1 (2 * k + 1) ≠ rT 0 (2 * k + 1) ∧ rT 1 (2 * k + 1) ≠ rT 0 (2 * k) ∧ rT 1 (2 * k + 1) ≠ rG k ∧ rT 1 (2 * k + 1) ≠ rH k := by decide
theorem flRegsB : ∀ k < 4,
    rT 1 (2 * k + 1) ≠ rT 1 (2 * k) ∧
    rH k ≠ rT 1 (2 * k) ∧ rH k ≠ rT 1 (2 * k + 1) ∧ rG k ≠ rH k ∧ rG k ≠ rT 1 (2 * k + 1) ∧ rG k ≠ rT 1 (2 * k) ∧ rG k ≠ rT 0 (2 * k) ∧
    rT 0 (2 * k) ≠ rT 0 (2 * k + 1) ∧ rT 0 (2 * k) ≠ rG k := by decide
theorem flRegsC : ∀ k < 4,
    rT 0 (2 * k) ≠ rH k ∧ rT 0 (2 * k) ≠ rT 1 (2 * k + 1) ∧ rT 0 (2 * k) ≠ rT 1 (2 * k) ∧
    rT 0 (2 * k + 1) ≠ rT 0 (2 * k) ∧ rT 0 (2 * k + 1) ≠ rG k ∧ rT 0 (2 * k + 1) ≠ rH k ∧ rT 0 (2 * k + 1) ≠ rT 1 (2 * k + 1) ∧
      rT 0 (2 * k + 1) ≠ rT 1 (2 * k) := by decide

/-- The bytes of registers `k` added to the sums. -/
theorem flush_one {k : Nat} (hk : k < 4) {X : Nat → Nat → Nat} {A : Nat → Nat → Nat} {c0 : Nat} {s : State} (hc0 : c0 + 64 ≤ 256)
    (hA : ∀ i < 2, ∀ j < 256, A i j ≤ 255) (hX : ∀ i < 2, ∀ j < 256, X i j ≤ 32768) (hb : Ba (A 0) (A 1) c0 k s)
    (hw : ∀ i < 2, ∀ l < 2, Wo (X i) c0 i (2 * k + l) s) :
    WP isa (.block (flush k)) s fun s' => (∀ i < 2, ∀ l < 2, Wo (fun j => X i j + A i j) c0 i (2 * k + l) s') ∧ VChg (flV k) s s' := by
  obtain ⟨xd, xc, xG, xH, xb, bd, bc, bG, bH⟩ := flRegsA k hk
  obtain ⟨ba, Ha, Hb, GH, Gb, Ga, Gc, cd, cG⟩ := flRegsB k hk
  obtain ⟨cH, cb, ca, dc, dG, dH, db, da⟩ := flRegsC k hk
  have low {x y : BitVec 128} (hx : ∀ e < 16, (vbyte x e).toNat = (A 0 (c0 + (16 * k + e)) + 16 * A 1 (c0 + (16 * k + e))) % 256)
      (hy : ∀ e < 16, (vbyte y e).toNat = A 1 (c0 + (16 * k + e))) : ∀ e < 16,
      (vbyte (VArr.b16.map2 (fun _ a b => a - b) x (VArr.b16.map2 (fun w a b => VShiftOp.shl.eval 4 w a b) 0 y)) e).toNat =
        A 0 (c0 + (16 * k + e)) := fun e he => by
    have a0 := hA 0 (by decide) (c0 + (16 * k + e)) (by omega_using [hk, he, hc0])
    rw [vbyte_map2 _ _ _ he, vbyte_map2 _ _ _ he]
    show (vbyte x e - vbyte y e <<< 4).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx e he, hy e he]
    omega_using [a0]
  have shl0 (d y : BitVec 128) : VArr.b16.map2 (fun w a b => VShiftOp.shl.eval 4 w a b) d y =
      VArr.b16.map2 (fun w a b => VShiftOp.shl.eval 4 w a b) 0 y := rfl
  have ad (i : Nat) (hi : i < 2) (h : Bool) {t b : BitVec 128}
      (ht : t = s.v (rT i (2 * k + h.toNat))) (hb : ∀ e < 16, (vbyte b e).toNat = A i (c0 + (16 * k + e))) : ∀ w < 8,
      (vhalf (ofVHalves fun e => vhalf t e + (vbyte b ((if h then 8 else 0) + e)).setWidth 16) w).toNat =
        X i (c0 + (8 * (2 * k + h.toNat) + w)) + A i (c0 + (8 * (2 * k + h.toNat) + w)) := fun w hw' => by
    have hl : h.toNat < 2 := by cases h <;> decide
    rw [uaddw_val h (X := fun w => X i (c0 + (8 * (2 * k + h.toNat) + w))) (Y := fun e => A i (c0 + (16 * k + e)))
      (fun w hw' => by rw [ht]; exact hw i hi _ hl w hw') hb (fun w hw' => hX i hi _ (by omega_using [hk, hl, hw', hc0])) hw']
    refine congrArg (fun j => X i (c0 + (8 * (2 * k + h.toNat) + w)) + A i (c0 + j)) ?_
    cases h
    · show 16 * k + (0 + w) = 8 * (2 * k + 0) + w; omega_using []
    · show 16 * k + (8 + w) = 8 * (2 * k + 1) + w; omega_using []
  have hG : ∀ e < 16, _ := fun e he => (hb e he).1
  have hH : ∀ e < 16, _ := fun e he => (hb e he).2
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => wp_vop rfl fun s5 h5 =>
    wp_vop rfl fun s6 h6 => WP.block_nil ⟨?_, ((((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).trans h5.chg).trans h6.chg⟩
  have v4 : s4.v (rG k) = VArr.b16.map2 (fun _ a b => a - b) (s.v (rG k)) (VArr.b16.map2 (fun w a b => VShiftOp.shl.eval 4 w a b) 0 (s.v (rH k))) := by
    refine h4.v.trans ?_
    rw [h3.v, h3.get _ GH, h2.get _ Gb, h1.get _ Ga, h2.get _ Hb, h1.get _ Ha]; exact congrArg _ (shl0 _ _)
  have G4 : ∀ e < 16, (vbyte (s4.v (rG k)) e).toNat = A 0 (c0 + (16 * k + e)) := by rw [v4]; exact low hG hH
  have H1 : ∀ e < 16, (vbyte (s1.v (rH k)) e).toNat = A 1 (c0 + (16 * k + e)) := by rw [h1.get _ Ha]; exact hH
  intro i hi l hl
  rcases cases2 hi with rfl | rfl <;> rcases cases2 hl with rfl | rfl
  · show ∀ w < 8, (vhalf (s6.v (rT 0 (2 * k))) w).toNat = _
    rw [h6.get _ cd, h5.v]
    exact ad 0 (by decide) false (by rw [h4.get _ cG, h3.get _ cH, h2.get _ cb, h1.get _ ca]; rfl) G4
  · show ∀ w < 8, (vhalf (s6.v (rT 0 (2 * k + 1))) w).toNat = _
    rw [h6.v]
    exact ad 0 (by decide) true (by rw [h5.get _ dc, h4.get _ dG, h3.get _ dH, h2.get _ db, h1.get _ da]; rfl) (by rw [h5.get _ Gc]; exact G4)
  · show ∀ w < 8, (vhalf (s6.v (rT 1 (2 * k))) w).toNat = _
    rw [h6.get _ xd, h5.get _ xc, h4.get _ xG, h3.get _ xH, h2.get _ xb, h1.v]
    exact ad 1 (by decide) false rfl hH
  · show ∀ w < 8, (vhalf (s6.v (rT 1 (2 * k + 1))) w).toNat = _
    rw [h6.get _ bd, h5.get _ bc, h4.get _ bG, h3.get _ bH, h2.v]
    exact ad 1 (by decide) true (by rw [h1.get _ ba]; rfl) H1

theorem flV_n1 : ∀ m < 4, ∀ i < 2, ∀ l < 8, l = 2 * m ∨ l = 2 * m + 1 ∨ rT i l ∉ flV m := by decide
theorem flV_n2 : ∀ m < 4, ∀ k < 4, k = m ∨ (rG k ∉ flV m ∧ rH k ∉ flV m) := by decide
theorem flV_n3 : ∀ m < 4, ∀ r ∈ flV m, r ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23,
    .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] := by decide

/-- The sums of the bytes of registers `k < m` added. -/
theorem flush_m {X : Nat → Nat → Nat} {A : Nat → Nat → Nat} {c0 : Nat} {s : State} (hc0 : c0 + 64 ≤ 256)
    (hA : ∀ i < 2, ∀ j < 256, A i j ≤ 255) (hX : ∀ i < 2, ∀ j < 256, X i j ≤ 32000) (hb : ∀ k < 4, Ba (A 0) (A 1) c0 k s)
    (hw : ∀ i < 2, ∀ l < 8, Wo (X i) c0 i l s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap flush)) s fun s' =>
      (∀ i < 2, ∀ l < 8, Wo (fun j => if j < c0 + 16 * m then X i j + A i j else X i j) c0 i l s') ∧
      (∀ k < 4, m ≤ k → s'.v (rG k) = s.v (rG k) ∧ s'.v (rH k) = s.v (rH k)) ∧
      VChg [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27,
        .v28, .v29, .v30, .v31] s s'
  | 0, _ => WP.block_nil ⟨fun i hi l hl => (hw i hi l hl).congr fun w _ => by rw [ite_eq_right (by omega_using [])],
      fun _ _ _ => ⟨rfl, rfl⟩, VChg.refl _ _⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (flush_m hc0 hA hX hb hw m (by omega_using [hm])) fun s1 ⟨w1, k1, c1⟩ => ?_
    have n1 := flV_n1 m (by omega_using [hm])
    have n2 := flV_n2 m (by omega_using [hm])
    have n3 := flV_n3 m (by omega_using [hm])
    refine WP.mono (flush_one (X := fun i j => if j < c0 + 16 * m then X i j + A i j else X i j) (by omega_using [hm]) hc0 hA
      (fun i hi j hj => by have := hX i hi j hj; have := hA i hi j hj; split <;> omega_arith)
      ((hb m (by omega_using [hm])).keep (k1 m (by omega_using [hm]) (Nat.le_refl m))) (fun i hi l hl => w1 i hi _ (by omega_using [hl, hm])))
      fun s2 ⟨w2, c2⟩ => ⟨fun i hi l hl => ?_, fun k hk hmk => ?_, (c1.trans c2).mono fun r hr => ?_⟩
    · by_cases e : l = 2 * m ∨ l = 2 * m + 1
      · have := w2 i hi (l - 2 * m) (by omega_using [e])
        rw [show 2 * m + (l - 2 * m) = l by omega_using [e]] at this
        refine this.congr fun w hw' => ?_
        try dsimp only
        rw [ite_eq_right (by omega_using [e, hw']), ite_eq_left (by omega_using [e, hw'])]
      · refine ((w1 i hi l hl).keep (c2.v _ (((n1 i hi l hl).resolve_left (by omega_using [e])).resolve_left (by omega_using [e])))).congr fun w hw' => ?_
        try dsimp only
        by_cases f : l < 2 * m
        · rw [ite_eq_left (by omega_using [f, hw']), ite_eq_left (by omega_using [f, hw'])]
        · rw [ite_eq_right (by omega_using [f, e, hw']), ite_eq_right (by omega_using [f, e, hw'])]
    · obtain ⟨r1, r2⟩ := (n2 k hk).resolve_left (by omega_using [hmk])
      obtain ⟨e1, e2⟩ := k1 k hk (by omega_using [hmk])
      exact ⟨(c2.v _ r1).trans e1, (c2.v _ r2).trans e2⟩
    · rcases List.mem_append.mp hr with h | h
      · exact h
      · exact n3 r h

theorem sub_toInt {x b : BitVec 32} (hx : x.toNat ≤ 65535) (hb : b.toNat ≤ 4096) : (x - b).toInt = (x.toNat : Int) - b.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  split <;> omega

/-- The words of a sum less the bias, from halfwords `v`. -/
theorem words_ok {v z c : BitVec 128} (hz : z = 0) (hc : ∀ e < 4, (vword c e).toNat = 4096) {Y : Nat → Nat}
    (hv : ∀ w < 8, (vhalf v w).toNat = Y w) {e : Nat} (he : e < 4) :
    (vword (VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip1.eval .h8 v z) c) e).toInt = (Y e : Int) - 4096 ∧
    (vword (VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip2.eval .h8 v z) c) e).toInt = (Y (4 + e) : Int) - 4096 := by
  obtain ⟨h1, h2⟩ := vword_zip_zero (x := v) (z := z) (fun _ _ => by rw [hz, vhalf_zero]) he
  have b1 := (vhalf v e).isLt
  have b2 := (vhalf v (4 + e)).isLt
  rw [MlKem.AArch64.vword_map2 _ _ _ he, MlKem.AArch64.vword_map2 _ _ _ he]
  rw [sub_toInt (by rw [h1]; omega_using [b1]) (by rw [hc e he]), sub_toInt (by rw [h2]; omega_using [b2]) (by rw [hc e he]), h1, h2, hc e he,
    hv _ (by omega_using [he]), hv _ (by omega_using [he])]
  exact ⟨rfl, rfl⟩


/-! ## The sums to the polynomials -/

/-- The constants: 4096 in every word, and zero. -/
structure Cn (s : State) : Prop where
  b : ∀ e < 4, (vword (s.v .v2) e).toNat = 4096
  z : s.v .v3 = 0

theorem Cn.keep {s s' : State} (h : Cn s) (h1 : s'.v .v2 = s.v .v2) (h2 : s'.v .v3 = s.v .v3) : Cn s' :=
  ⟨fun e he => by rw [h1]; exact h.b e he, by rw [h2]; exact h.z⟩

/-- What storing coefficients `a` to `z` changes. -/
structure Put (f : Addr) (X : Nat → Nat) (a z : Nat) (s s' : State) : Prop where
  co : ∀ i < 256, a ≤ i → i < z → (coeffAt s'.mem f i).toInt = (X i : Int) - 4096
  ne : ∀ i < 256, (i < a ∨ z ≤ i) → coeffAt s'.mem f i = coeffAt s.mem f i
  fr : Frame [pR f] s.mem s'.mem
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  v : ∀ r, r ∉ [VReg.v0, .v1] → s'.v r = s.v r

theorem Put.refl (f : Addr) (X : Nat → Nat) (a : Nat) (s : State) : Put f X a a s s :=
  ⟨fun _ _ h h' => absurd h' (Nat.not_lt.mpr h), fun _ _ _ => rfl, Frame.refl _ _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Put.trans {f : Addr} {X : Nat → Nat} {a z z' : Nat} {s s' s'' : State} (h : Put f X a z s s') (h' : Put f X z z' s' s'')
    (haz : a ≤ z) (hz : z ≤ z') : Put f X a z' s s'' where
  co i hi h1 h2 := by
    by_cases e : i < z
    · rw [h'.ne i hi (.inl e)]; exact h.co i hi h1 e
    · exact h'.co i hi (by omega_using [e]) h2
  ne i hi h1 := by rw [h'.ne i hi (by omega_using [h1, haz, hz]), h.ne i hi (by omega_using [h1, haz, hz])]
  fr := h.fr.trans h'.fr
  gpr := h'.gpr.trans h.gpr
  rd := h'.rd.trans h.rd
  wr := h'.wr.trans h.wr
  sp := h'.sp.trans h.sp
  v r hr := (h'.v r hr).trans (h.v r hr)

theorem rT_cn : ∀ i < 2, ∀ k < 8, rT i k ≠ .v0 ∧ rT i k ∉ [VReg.v0, .v1] ∧ rT i k ∉ [VReg.v2, .v3] := by decide

/-- The sums `k` of polynomial `i` stored. -/
theorem fin_ok {p : Reg} {i k : Nat} (hi : i < 2) (hk : k < 8) {f : Addr} {c0 : Nat} {X : Nat → Nat} (hc0 : c0 + 64 ≤ 256)
    {s : State} (hc : Cn s) (ha : s.gpr p = coeffAddr f c0) (hw : ∀ a, (pR f).Contains a 16 → InRegions s.wr a 16) (hs : Wo X c0 i k s) :
    WP isa (.block (fin p i k)) s (Put f X (c0 + 8 * k) (c0 + 8 * (k + 1)) s) := by
  have n1 := (rT_cn i hi k hk).1
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => ?_
  have g4 : VChg [.v0, .v1] s s4 := (((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).mono
  have l := fun e he => words_ok hc.z hc.b (v := s.v (rT i k)) (Y := fun w => X (c0 + (8 * k + w))) hs (e := e) he
  have r4 : s4.v .v0 = VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip1.eval .h8 (s.v (rT i k)) (s.v .v3)) (s.v .v2) := by
    rw [h4.get .v0, h3.v, h2.get .v0, h1.v, h2.get .v2, h1.get .v2]
  have r5 : s4.v .v1 = VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip2.eval .h8 (s.v (rT i k)) (s.v .v3)) (s.v .v2) := by
    rw [h4.v, h3.get .v1, h2.v, h3.get .v2, h2.get .v2, h1.get .v2, h1.get _ n1, h1.get .v3]
  have e4 : coeffAddr f (c0 + 8 * k) + BitVec.ofNat 64 16 = coeffAddr f (c0 + 8 * k + 4) := coeffAddr_add f (c0 + 8 * k) 4
  have c1 : (pR f).Contains (coeffAddr f (c0 + 8 * k)) 16 := Offset.contains_base f (by omega_using [hk, hc0]) (by omega_using [hk, hc0])
  have c2 : (pR f).Contains (coeffAddr f (c0 + 8 * k + 4)) 16 := Offset.contains_base f (by omega_using [hk, hc0]) (by omega_using [hk, hc0])
  have hin {a : Addr} (h : (pR f).Contains a 16) : InRegions s4.wr a 16 := by rw [g4.wr]; exact hw a h
  refine wp_stpq (a := coeffAddr f (c0 + 8 * k)) ⟨by omega_using [], by omega_using [hk]⟩ (by
    rw [g4.gpr, ha, show 32 * k = 4 * (8 * k) by omega_using [], coeffAddr_add]) (hin c1) (by rw [e4]; exact hin c2) fun s5 h5 => WP.block_nil ?_
  have hm := h5.mem
  rw [e4, g4.mem] at hm
  refine ⟨fun j hj h1 h2 => ?_, fun j hj h1 => ?_, ?_, h5.gpr.trans g4.gpr, h5.rd.trans g4.rd, h5.wr.trans g4.wr, h5.sp.trans g4.sp,
    fun r hr => by rw [h5.v, g4.v r hr]⟩
  · rw [hm, Arith.Neon.coeffAt_write16 _ _ (by omega_using [hk, hc0]) _ hj]
    split
    · rename_i h
      rw [r5, (l _ (by omega_using [h])).2]
      exact congrArg (fun i => (X i : Int) - 4096) (by omega_using [h])
    · rename_i h
      rw [Arith.Neon.coeffAt_write16 _ _ (by omega_using [hk, hc0]) _ hj, ite_eq_left (by omega_using [h, h1, h2]), r4,
        (l _ (by omega_using [h, h1, h2])).1]
      exact congrArg (fun i => (X i : Int) - 4096) (by omega_using [h1])
  · rw [hm, Arith.Neon.coeffAt_write16 _ _ (by omega_using [hk, hc0]) _ hj, ite_eq_right (by omega_using [h1]),
      Arith.Neon.coeffAt_write16 _ _ (by omega_using [hk, hc0]) _ hj, ite_eq_right (by omega_using [h1])]
  · rw [hm]
    exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ c1).write (List.mem_singleton_self _) _ c2

/-- The sums of polynomial `i` stored. -/
theorem fins_ok {p : Reg} {i : Nat} (hi : i < 2) {f : Addr} {c0 : Nat} {X : Nat → Nat} (hc0 : c0 + 64 ≤ 256)
    {s : State} (hc : Cn s) (ha : s.gpr p = coeffAddr f c0) (hw : ∀ a, (pR f).Contains a 16 → InRegions s.wr a 16)
    (hs : ∀ k < 8, Wo X c0 i k s) : ∀ m ≤ 8,
    WP isa (.block ((List.range m).flatMap (fin p i))) s (Put f X c0 (c0 + 8 * m) s)
  | 0, _ => WP.block_nil (Put.refl ..)
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (fins_ok hi hc0 hc ha hw hs m (by omega_using [hm])) fun s1 h1 => ?_
    exact WP.mono (fin_ok hi (by omega_using [hm]) hc0 (hc.keep (h1.v _ (by decide)) (h1.v _ (by decide))) (by rw [h1.gpr, ha])
      (by rw [h1.wr]; exact hw) ((hs m (by omega_using [hm])).keep (h1.v _ (rT_cn i hi m (by omega_using [hm])).2.1)))
      fun s2 h2 => h1.trans h2 (by omega_using []) (by omega_using [])

/-! ## The loops -/

/-- `vg_mldsa_sum_windows{η}(f = x0, w = x1, e = x2, steps = x3, group = x4, b = x5)`. -/
def swK (η : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .x1, 244⟩, ⟨s.gpr .x2, 1024⟩, ⟨s.gpr .x5, 512⟩] ∧ s.wr = [⟨s.gpr .x0, 2048⟩] ∧
    (⟨s.gpr .x0, 2048⟩ : Region).Disjoint ⟨s.gpr .x1, 244⟩ ∧ (⟨s.gpr .x0, 2048⟩ : Region).Disjoint ⟨s.gpr .x2, 1024⟩ ∧
    (⟨s.gpr .x0, 2048⟩ : Region).Disjoint ⟨s.gpr .x5, 512⟩ ∧
    PairPre η s.mem (s.gpr .x1) (s.gpr .x2) (s.gpr .x5) (s.gpr .x3).toNat (s.gpr .x4).toNat
  post s s' := ∀ i < 2, ∀ j < 256, (coeffAt s'.mem (s.gpr .x0 + BitVec.ofNat 64 (1024 * i)) j).toInt =
    ((halfAt s.mem (s.gpr .x5) j).toNat + nibSum i s.mem (s.gpr .x1) (s.gpr .x2) (stepWins η * (s.gpr .x3).toNat) j : Nat) - (4096 : Int)
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧
    s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.gpr .x5 = s₂.gpr .x5 ∧ s₁.sp = s₂.sp ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .x1) (4 * (stepWins η * (s₁.gpr .x3).toNat))) =
      Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .x1) (4 * (stepWins η * (s₂.gpr .x3).toNat)))

theorem stepWins_le (η : Nat) : 0 < stepWins η ∧ stepWins η ≤ 2 := by unfold stepWins; split <;> decide

section
variable (η : Nat) (σ : State)
abbrev fA : Addr := σ.gpr .x0
abbrev wA : Addr := σ.gpr .x1
abbrev eA : Addr := σ.gpr .x2
abbrev bA : Addr := σ.gpr .x5
abbrev stp : Nat := (σ.gpr .x3).toNat
abbrev grp : Nat := (σ.gpr .x4).toNat
/-- Where polynomial `i` goes. -/
abbrev fI (i : Nat) : Addr := fA σ + BitVec.ofNat 64 (1024 * i)
/-- The offset of window `k`, and coefficient `j` of it in polynomial `i`. -/
abbrev off (k : Nat) : Nat := (coeffAt σ.mem (wA σ) k).toNat
@[inherit_doc off] abbrev T (i j k : Nat) : Nat := nib i (winByte σ.mem (eA σ) (off σ k) j)
/-- The sums of the windows of step `n`, of those of `m` steps from the `n`th, and of the first `n`. -/
abbrev St (i n j : Nat) : Nat := sumNat (fun r => T σ i j (stepWins η * n + r)) (stepWins η)
@[inherit_doc St] abbrev D (i n m j : Nat) : Nat := sumNat (fun r => T σ i j (stepWins η * n + r)) (stepWins η * m)
@[inherit_doc St] abbrev X (i n j : Nat) : Nat := (halfAt σ.mem (bA σ) j).toNat + sumNat (T σ i j) (stepWins η * n)

/-- Where the sums of the second polynomial wait in pass `t`. -/
abbrev sA (t : Nat) : Addr := coeffAddr (fI σ 1) (64 * t)

/-- What holds in pass `t`, with `v` in `x10`. -/
structure Env (t : Nat) (v : BitVec 64) (s : State) : Prop where
  x0 : s.gpr .x0 = coeffAddr (fI σ 0) (64 * t)
  x11 : s.gpr .x11 = sA σ t
  x2 : s.gpr .x2 = eA σ + BitVec.ofNat 64 (64 * t)
  x3 : s.gpr .x3 = σ.gpr .x3
  x4 : s.gpr .x4 = σ.gpr .x4
  x5 : s.gpr .x5 = bA σ + BitVec.ofNat 64 (2 * (64 * t))
  x10 : s.gpr .x10 = v
  co : ∀ i < 2, ∀ j < 64 * t, (coeffAt s.mem (fI σ i) j).toInt = (X η σ i (stp σ) j : Int) - 4096
  fr : Frame [⟨fA σ, 2048⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp

/-- After the first `n` steps. -/
structure Gr (t : Nat) (v : BitVec 64) (n : Nat) (s : State) : Prop where
  env : Env η σ t v s
  x8 : s.gpr .x8 = BitVec.ofNat 64 (stp σ - n)
  x1 : s.gpr .x1 = coeffAddr (wA σ) (stepWins η * n)
  sums : ∀ i < 2, ∀ k < 8, Wo (X η σ i n) (64 * t) i k s
  sg : Sg (X η σ 1 n) (64 * t) (sA σ t) s.mem

/-- After `m` steps of the group of `g` from the `n`th. -/
structure Wi (t : Nat) (v : BitVec 64) (n g m : Nat) (s : State) : Prop where
  env : Env η σ t v s
  x8 : s.gpr .x8 = BitVec.ofNat 64 (stp σ - (n + g))
  x1 : s.gpr .x1 = coeffAddr (wA σ) (stepWins η * (n + m))
  sums : ∀ k < 8, Wo (X η σ 0 n) (64 * t) 0 k s
  sg : Sg (X η σ 1 n) (64 * t) (sA σ t) s.mem
  bytes : ∀ k < 4, Ba (D η σ 0 n m) (D η σ 1 n m) (64 * t) k s
end

variable {η : Nat} {σ : State}

theorem sub1_ok (r : Reg) (s : State) : WP isa (.block [.subImm .x r r 1]) s fun s' =>
    Gp [r] s s' ∧ s'.gpr r = s.gpr r - BitVec.ofNat 64 1 := by
  arun
  gpd

theorem mv_ok (s : State) : WP isa (.block [.movz .w .x9 4096 0]) s fun s' => Gp [.x9] s s' ∧ s'.gpr .x9 = BitVec.ofNat 64 4096 := by
  arun
  gpd

theorem sA_eq (t : Nat) : sA σ t = fA σ + BitVec.ofNat 64 (1024 + 256 * t) := by
  rw [sA, coeffAddr, fI, Offset.add_add]
  exact congrArg (fA σ + BitVec.ofNat 64 ·) (by omega_using [])

theorem envOf {t : Nat} {v : BitVec 64} {rs : List Reg} {vs : List VReg} {s s' : State} (g : Gv rs vs s s') (h : Env η σ t v s)
    (hr : ∀ r ∈ [Reg.x0, .x11, .x2, .x3, .x4, .x5, .x10], r ∉ rs := by decide) : Env η σ t v s' :=
  have g' (r : Reg) (h : r ∈ [Reg.x0, .x11, .x2, .x3, .x4, .x5, .x10]) : s'.gpr r = s.gpr r := g.gpr r (hr r h)
  ⟨by rw [g' _ (by decide), h.x0], by rw [g' _ (by decide), h.x11], by rw [g' _ (by decide), h.x2], by rw [g' _ (by decide), h.x3],
    by rw [g' _ (by decide), h.x4], by rw [g' _ (by decide), h.x5], by rw [g' _ (by decide), h.x10],
    by rw [g.mem]; exact h.co, by rw [g.mem]; exact h.fr, g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp⟩

/-- A store to where the sums of the second polynomial wait keeps the coefficients so far. -/
theorem Env.stage {t : Nat} {v : BitVec 64} {s s' : State} (h : Env η σ t v s) (ht : 64 * t + 64 ≤ 256)
    (fr : Frame [⟨sA σ t, 128⟩] s.mem s'.mem) (gpr : s'.gpr = s.gpr) (rd : s'.rd = s.rd) (wr : s'.wr = s.wr) (sp : s'.sp = s.sp) :
    Env η σ t v s' := by
  rw [sA_eq] at fr
  refine ⟨by rw [gpr, h.x0], by rw [gpr, h.x11], by rw [gpr, h.x2], by rw [gpr, h.x3], by rw [gpr, h.x4], by rw [gpr, h.x5],
    by rw [gpr, h.x10], fun i hi j hj => ?_, h.fr.trans (fr.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base (fA σ) (by omega_using [ht])⟩), rd.trans h.rd, wr.trans h.wr, sp.trans h.sp⟩
  rw [← h.co i hi j hj, coeffAt_eq, coeffAt_eq, coeffAddr, fI, Offset.add_add]
  refine congrArg BitVec.toInt (fr.readW (r := ⟨fA σ + BitVec.ofNat 64 (1024 * i), 256 * t⟩) ?_ (fun r hr => ?_) (by decide))
  · rw [← Offset.add_add]
    exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj, ht])
  · rw [List.mem_singleton.mp hr]
    exact Offset.disjoint (fA σ) (by rcases cases2 hi with rfl | rfl <;> omega_using []) (by omega_using [hi, ht]) (by omega_using [ht])

theorem next_ok (hη : η = 2 ∨ η = 4) (s : State) : WP isa (.block (next η)) s fun s' => Gp [.x6, .x1, .x2, .x5, .x0, .x11, .x10] s s' ∧
    s'.gpr .x1 = s.gpr .x1 - s.gpr .x3 <<< (if η = 2 then 3 else 2) ∧
    s'.gpr .x2 = s.gpr .x2 + BitVec.ofNat 64 64 ∧ s'.gpr .x5 = s.gpr .x5 + BitVec.ofNat 64 128 ∧ s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 256 ∧
    s'.gpr .x11 = s.gpr .x11 + BitVec.ofNat 64 256 ∧ s'.gpr .x10 = s.gpr .x10 - BitVec.ofNat 64 1 := by
  rcases hη with rfl | rfl
  · show WP isa (.block [.lsl .x .x6 .x3 3, .sub .x .x1 .x1 .x6, .addImm .x .x2 .x2 64, .addImm .x .x5 .x5 128, .addImm .x .x0 .x0 256,
      .addImm .x .x11 .x11 256, .subImm .x .x10 .x10 1]) s _
    arun
    gpd
  · show WP isa (.block [.lsl .x .x6 .x3 2, .sub .x .x1 .x1 .x6, .addImm .x .x2 .x2 64, .addImm .x .x5 .x5 128, .addImm .x .x0 .x0 256,
      .addImm .x .x11 .x11 256, .subImm .x .x10 .x10 1]) s _
    arun
    gpd

/-- `rs` cleared. -/
theorem zeros_ok : ∀ (rs : List VReg) (s : State) {is : List Instr} {Q : State → Prop},
    (∀ s', (∀ r ∈ rs, s'.v r = 0) → VChg rs s s' → WP isa (.block is) s' Q) → WP isa (.block (zeros rs ++ is)) s Q
  | [], s, _, _, k => k s (fun _ h => absurd h List.not_mem_nil) (VChg.refl _ _)
  | r :: rs, s, is, _, k => by
    show WP isa (.block (.vop (.movi0 r) :: (zeros rs ++ is))) s _
    refine wp_vop rfl fun s1 h1 => zeros_ok rs s1 fun s' z c => k s' (fun r' hr' => ?_) (h1.chg.trans c)
    by_cases e : r' ∈ rs
    · exact z r' e
    · rcases List.mem_cons.mp hr' with rfl | h
      · rw [c.v _ e]; exact h1.v
      · exact absurd h e

section
variable (hp : (swK η).pre σ)
include hp

/-! What the preconditions give. -/

theorem pp : PairPre η σ.mem (wA σ) (eA σ) (bA σ) (stp σ) (grp σ) := hp.2.2.2.2.2

omit hp in
theorem step_lt {n r : Nat} (hn : n < stp σ) (hr : r < stepWins η) : stepWins η * n + r < stepWins η * stp σ :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) (Nat.mul_le_mul_left (stepWins η) hn)

theorem stp61 : stp σ ≤ 61 := Nat.le_trans (Nat.le_mul_of_pos_left _ (stepWins_le η).1) (pp hp).steps61

theorem T_le {i j k : Nat} (hi : i < 2) (hj : j < 256) (hk : k < stepWins η * stp σ) : stepWins η * T σ i j k ≤ 15 := by
  have : off σ k ≤ 768 := (pp hp).off k hk
  exact (pp hp).fits (off σ k + j) (by omega_using [this, hj]) i hi

theorem St_le {i n j : Nat} (hi : i < 2) (hj : j < 256) (hn : n < stp σ) : St η σ i n j ≤ 15 := by
  have h {r : Nat} (hr : r < stepWins η) := T_le hp hi hj (step_lt hn hr)
  have w := stepWins_le η
  unfold St
  rcases (show stepWins η = 1 ∨ stepWins η = 2 by omega_using [w]) with e | e <;> rw [e] at h ⊢
  · have := h (r := 0) (by decide)
    show 0 + T σ i j (1 * n + 0) ≤ 15; omega_using [this]
  · have h0 := h (r := 0) (by decide)
    have h1 := h (r := 1) (by decide)
    show 0 + T σ i j (2 * n + 0) + T σ i j (2 * n + 1) ≤ 15; omega_using [h0, h1]

omit hp in
theorem D_succ (i n m j : Nat) : D η σ i n (m + 1) j = D η σ i n m j + St η σ i (n + m) j := by
  unfold D St
  rw [Nat.mul_succ, Proof.MlDsa.sumNat_add]
  exact congrArg (_ + ·) (Proof.MlDsa.sumNat_congr fun k _ => congrArg (T σ i j) (by rw [Nat.mul_add, Nat.add_assoc]))

omit hp in
theorem X_add (i n m j : Nat) : X η σ i n j + D η σ i n m j = X η σ i (n + m) j := by
  unfold D X
  rw [Nat.mul_add, Proof.MlDsa.sumNat_add, Nat.add_assoc]

theorem D_le {i n j : Nat} (hi : i < 2) (hj : j < 256) : ∀ {m : Nat}, n + m ≤ stp σ → D η σ i n m j ≤ m * 15
  | 0, _ => Nat.le_of_eq (by unfold D; rw [Nat.mul_zero]; rfl)
  | m + 1, h => by
    rw [D_succ, Nat.succ_mul]
    exact Nat.add_le_add (D_le hi hj (Nat.le_of_succ_le h)) (St_le hp hi hj h)

theorem X_le {i n j : Nat} (hi : i < 2) (hj : j < 256) (hn : n ≤ stp σ) : X η σ i n j ≤ 32000 := by
  have h61 := stp61 hp
  have b := (pp hp).base j hj
  have d := D_le hp hi hj (n := 0) (m := n) (by omega_using [hn])
  have := X_add (η := η) (σ := σ) i 0 n j
  rw [Nat.zero_add] at this
  have x0 : X η σ i 0 j = (halfAt σ.mem (bA σ) j).toNat := by unfold X; rw [Nat.mul_zero]; rfl
  omega_using [h61, b, d, this, x0, hn]

omit hp in
theorem winByte_nibs (k j : Nat) : winByte σ.mem (eA σ) (off σ k) j = T σ 0 j k + 16 * T σ 1 j k := nibs _

omit hp in
/-- Two bytes whose halves add up without a carry. -/
theorem nib_add {a b c d : Nat} (h0 : a + c ≤ 15) (h1 : b + d ≤ 15) : (a + 16 * b + (c + 16 * d)) % 2 ^ 8 = a + c + 16 * (b + d) := by
  omega_using [h0, h1]

omit hp in
variable (σ) in
/-- The steps of the group from the `n`th. -/
abbrev gs (n : Nat) : Nat := min (grp σ) (stp σ - n)

theorem gs_ok {n : Nat} (hn : n < stp σ) : 0 < gs σ n ∧ n + gs σ n ≤ stp σ ∧ gs σ n ≤ grp σ := by
  have hg0 : 0 < grp σ := (pp hp).group0
  unfold gs
  omega_using [hn, hg0]

omit hp in
theorem cnt_ok (s : State) : WP isa (.block [.subs .x .x9 .x8 .x4, .csel .x .x7 .x4 .x8, .sub .x .x8 .x8 .x7]) s fun s' => Gp [.x9, .x7, .x8] s s' ∧
    s'.gpr .x7 = BitVec.ofNat 64 (min (s.gpr .x4).toNat (s.gpr .x8).toNat) ∧ s'.gpr .x8 = s.gpr .x8 - s'.gpr .x7 := by
  have e1 : ∃ s1, exec (.subs .x .x9 .x8 .x4) s = some s1 ∧ Gp [.x9] s s1 ∧ s1.c = decide ((s.gpr .x4).toNat ≤ (s.gpr .x8).toNat) := by
    refine ⟨_, rfl, ⟨fun r h => ?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · rw [List.mem_singleton] at h
      rw [RegUpd.gpr_addWithCarry]; simp only [h, ite_false]
    · rw [RegUpd.c_addWithCarry]
      simp only [State.read, Size.bits, BitVec.setWidth_eq, Bool.toNat_true, BitVec.toNat_not]
      have := (s.gpr .x4).isLt
      have := (s.gpr .x8).isLt
      exact decide_eq_decide.mpr (by omega)
  obtain ⟨s1, e1, g1, c1⟩ := e1
  refine WP.cons e1 (WP.cons (s' := s1.write .x .x7 (if s1.c then s1.gpr .x4 else s1.gpr .x8)) ?_ ?_)
  · simp only [exec, State.read, Size.bits, BitVec.setWidth_eq]
  have g2 := g1.trans (Gp.write s1 .x7 (if s1.c then s1.gpr .x4 else s1.gpr .x8))
  have r2 := MlKem.AArch64.write_x_gpr s1 .x7 (if s1.c then s1.gpr .x4 else s1.gpr .x8)
  generalize s1.write .x .x7 (if s1.c then s1.gpr .x4 else s1.gpr .x8) = s2 at g2 r2
  have r7 : s2.gpr .x7 = BitVec.ofNat 64 (min (s.gpr .x4).toNat (s.gpr .x8).toNat) := by
    rw [r2, c1, g1.get .x4, g1.get .x8]
    by_cases h : (s.gpr .x4).toNat ≤ (s.gpr .x8).toNat
    · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_left h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [decide_eq_false h, ite_eq_right (by decide), Nat.min_eq_right (Nat.le_of_not_le h), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (Q := fun (s3 : State) => Gp [.x8] s2 s3 ∧ s3.gpr .x8 = s2.gpr .x8 - s2.gpr .x7) (by arun; gpd) fun s3 ⟨g3, r3⟩ =>
    ⟨(g2.trans g3).mono, by rw [g3.get .x7, r7], by rw [r3, g2.get .x8, g3.get .x7]⟩

omit hp in
theorem eval_cnt {s : State} {r : Reg} {k : Nat} (hk : k < 2 ^ 64) (h : s.gpr r = BitVec.ofNat 64 k) : isa.eval (.nonzero .x r) s = some (!decide (k = 0)) := by
  rw [MlKem.AArch64.eval_nonzero, h]
  refine congrArg some ?_
  by_cases e : k = 0
  · subst e; rfl
  · rw [decide_eq_false e]
    exact bne_iff_ne.mpr fun h => e (by have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; simpa [Nat.mod_eq_of_lt hk] using this)


omit hp in
theorem mov8_ok (s : State) : WP isa (.block [.addImm .x .x8 .x3 0]) s fun s' => Gp [.x8] s s' ∧ s'.gpr .x8 = s.gpr .x3 := by
  arun
  gpd


omit hp in
theorem contains_in {p a : Addr} {d n k m : Nat} (h : d + n ≤ m) (hm : m < 2 ^ 64) (hc : (⟨p + BitVec.ofNat 64 d, n⟩ : Region).Contains a k) :
    (⟨p, m⟩ : Region).Contains a k := by
  simp only [Region.Contains] at hc
  have e : a = p + BitVec.ofNat 64 (d + (a - (p + BitVec.ofNat 64 d)).toNat) := by
    rw [← Offset.add_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact Offset.contains_base p (by omega_using [h, hc]) (by omega_using [h, hm, hc])

end

section
variable (hp : (swK η).pre σ) {t : Nat} (ht : 64 * t + 64 ≤ 256) {v : BitVec 64}
include hp

/-! The windows. -/

theorem off_eq {s : State} (h : Env η σ t v s) {k : Nat} (hk : k < stepWins η * stp σ) :
    s.mem.readW (coeffAddr (wA σ) k) 32 = coeffAt σ.mem (wA σ) k := by
  have h61 := (pp hp).steps61
  rw [coeffAt_eq]
  exact h.fr.readW (Offset.contains_base (wA σ) (d := 4 * k) (n := 4) (k := 244) (by omega_using [hk, h61]) (by omega_using [hk, h61]))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.1.symm) (by decide)

/-- The load of an offset. -/
theorem winA_ok {k : Nat} (hk : k < stepWins η * stp σ) {d : Reg} (hd : d = .x6 ∨ d = .x9) {s : State} (h : Env η σ t v s)
    (hs : s.gpr .x1 = coeffAddr (wA σ) k) :
    WP isa (.block (winA d)) s fun s' =>
      s'.gpr d = eA σ + BitVec.ofNat 64 (64 * t + off σ k) ∧ s'.gpr .x1 = coeffAddr (wA σ) (k + 1) ∧ Gp [d, .x1] s s' := by
  have h61 := (pp hp).steps61
  have hr : InRegions (s.rd ++ s.wr) (coeffAddr (wA σ) k) 4 := ⟨⟨wA σ, 244⟩, by rw [h.rd, hp.1]; simp,
    Offset.contains_base (wA σ) (d := 4 * k) (n := 4) (k := 244) (by omega_using [hk, h61]) (by omega_using [hk, h61])⟩
  have e4 : coeffAddr (wA σ) k + BitVec.ofNat 64 4 = coeffAddr (wA σ) (k + 1) := coeffAddr_add (wA σ) k 1
  have e : BitVec.setWidth 64 (coeffAt σ.mem (wA σ) k) + (eA σ + BitVec.ofNat 64 (64 * t)) = eA σ + BitVec.ofNat 64 (64 * t + off σ k) := by
    rw [BitVec.add_comm, show BitVec.setWidth 64 (coeffAt σ.mem (wA σ) k) = BitVec.ofNat 64 (off σ k) from (BitVec.ofNat_toNat ..).symm,
      Offset.add_add]
  rcases hd with rfl | rfl
  · unfold winA
    arun [hs, hr]
    refine ⟨by rw [off_eq hp h hk, h.x2, e], e4, ?_⟩
    gpd
  · unfold winA
    arun [hs, hr]
    refine ⟨by rw [off_eq hp h hk, h.x2, e], e4, ?_⟩
    gpd

include ht in
/-- 16 bytes of a window, in memory. -/
theorem win_rd {k l : Nat} (hk : k < stepWins η * stp σ) (hl : l < 4) {s : State} (h : Env η σ t v s) :
    InRegions (s.rd ++ s.wr) (eA σ + BitVec.ofNat 64 (64 * t + off σ k) + BitVec.ofNat 64 (16 * l)) 16 ∧
    ∀ e < 16, (vbyte (s.mem.read (eA σ + BitVec.ofNat 64 (64 * t + off σ k) + BitVec.ofNat 64 (16 * l)) 16) e).toNat =
      winByte σ.mem (eA σ) (off σ k) (64 * t + (16 * l + e)) := by
  have ho : off σ k ≤ 768 := (pp hp).off k hk
  refine ⟨⟨⟨eA σ, 1024⟩, by rw [h.rd, hp.1]; simp, ?_⟩, fun e he => ?_⟩
  · rw [Offset.add_add]
    exact Offset.contains_base (eA σ) (by omega_using [ht, ho, hl]) (by omega_using [ht, ho, hl])
  · rw [vbyte_read _ _ he, Offset.add_add, Offset.add_add,
      show 64 * t + off σ k + (16 * l + e) = off σ k + (64 * t + (16 * l + e)) by omega_using []]
    exact congrArg BitVec.toNat (h.fr.bytes (R := ⟨eA σ, 1024⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.1.symm)
      (show 1024 ≤ 2 ^ 64 by decide) (by show _ < 1024; omega_using [ht, ho, hl, he]))

/-- What a load of a window gives. -/
abbrev Ld (σ : State) (t k l : Nat) (x : BitVec 128) : Prop := ∀ e < 16, (vbyte x e).toNat = winByte σ.mem (eA σ) (off σ k) (64 * t + (16 * l + e))

/-- The load of 32 bytes of a window. -/
theorem ldw_ok (ht : 64 * t + 64 ≤ 256) {k j : Nat} (hk : k < stepWins η * stp σ) (hj : j < 2) {t1 t2 : VReg} {d : Reg} (h12 : t1 ≠ t2)
    {is : List Instr} {Q : State → Prop} {s : State}
    (h : Env η σ t v s) (hd : s.gpr d = eA σ + BitVec.ofNat 64 (64 * t + off σ k))
    (K : ∀ s', VChg [t1, t2] s s' → Ld σ t k (2 * j) (s'.v t1) → Ld σ t k (2 * j + 1) (s'.v t2) → WP isa (.block is) s' Q) :
    WP isa (.block (.ldpq t1 t2 d (32 * j) :: is)) s Q := by
  obtain ⟨i0, r0⟩ := win_rd hp ht hk (l := 2 * j) (by omega_using [hj]) h
  obtain ⟨i1, r1⟩ := win_rd hp ht hk (l := 2 * j + 1) (by omega_using [hj]) h
  rw [← ad16] at i1 r1
  exact wp_ldpq ⟨h12, by omega_using [], by omega_using [hj]⟩ (by rw [hd]; exact congrArg (_ + BitVec.ofNat 64 ·) (by omega_using []))
    i0 i1 fun s' c e1 e2 => K s' c (by rw [e1]; exact r0) (by rw [e2]; exact r1)

/-- What `fetch` does. -/
abbrev Fe (η : Nat) (σ : State) (t n : Nat) (s s' : State) : Prop :=
  (∀ l < 4, ∀ e < 16, (vbyte (s'.v (rL l)) e).toNat = St η σ 0 n (64 * t + (16 * l + e)) + 16 * St η σ 1 n (64 * t + (16 * l + e))) ∧
  s'.gpr .x1 = coeffAddr (wA σ) (stepWins η * (n + 1)) ∧ Gv [.x6, .x9, .x1] [.v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] s s'

omit hp in
theorem fetch4_ok (hp : (swK 4).pre σ) (ht : 64 * t + 64 ≤ 256) {n : Nat} (hn : n < stp σ) {s : State} (h : Env 4 σ t v s)
    (hs : s.gpr .x1 = coeffAddr (wA σ) (stepWins 4 * n)) : WP isa (.block (fetch 4)) s (Fe 4 σ t n s) := by
  have k0 := step_lt (η := 4) hn (r := 0) (by decide)
  show WP isa (.block (winA .x6 ++ ([.ldpq .v24 .v25 .x6 (32 * 0), .ldpq .v26 .v27 .x6 (32 * 1)] : List Instr))) s _
  rw [WP.block_append_iff]
  refine WP.mono (winA_ok hp k0 (.inl rfl) h hs) fun s1 ⟨a1, b1, g1⟩ => ?_
  have e1 := envOf g1.gv h
  refine ldw_ok hp ht k0 (j := 0) (by decide) (by decide) e1 a1 fun s2 h2 l0 l1 => ?_
  refine ldw_ok hp ht k0 (j := 1) (by decide) (by decide) (envOf (chgGv h2) e1) (by rw [h2.gpr, a1]) fun s3 h3 l2 l3 => WP.block_nil ⟨fun l hl e he => ?_, ?_, ?_⟩
  · have hS (i j : Nat) : St 4 σ i n j = T σ i j (stepWins 4 * n + 0) := Nat.zero_add _
    rw [hS, hS, ← winByte_nibs]
    rcases cases4 hl with rfl | rfl | rfl | rfl
    · show (vbyte (s3.v .v24) e).toNat = _; rw [h3.get .v24]; exact l0 e he
    · show (vbyte (s3.v .v25) e).toNat = _; rw [h3.get .v25]; exact l1 e he
    · exact l2 e he
    · exact l3 e he
  · rw [h3.gpr, h2.gpr, b1]; rfl
  · exact ((g1.gv.trans (chgGv h2)).trans (chgGv h3)).mono

omit hp in
theorem fetch2_ok (hp : (swK 2).pre σ) (ht : 64 * t + 64 ≤ 256) {n : Nat} (hn : n < stp σ) {s : State} (h : Env 2 σ t v s)
    (hs : s.gpr .x1 = coeffAddr (wA σ) (stepWins 2 * n)) : WP isa (.block (fetch 2)) s (Fe 2 σ t n s) := by
  have k0 := step_lt (η := 2) hn (r := 0) (by decide)
  have k1 := step_lt (η := 2) hn (r := 1) (by decide)
  have key {x y : BitVec 128} {l : Nat} (hl : l < 4) (hx : Ld σ t (stepWins 2 * n + 0) l x) (hy : Ld σ t (stepWins 2 * n + 1) l y) (e : Nat)
      (he : e < 16) :
      (vbyte (VArr.b16.map2 (fun _ a b => a + b) x y) e).toNat = St 2 σ 0 n (64 * t + (16 * l + e)) + 16 * St 2 σ 1 n (64 * t + (16 * l + e)) := by
    have hj : 64 * t + (16 * l + e) < 256 := by omega_using [ht, hl, he]
    have hS (i : Nat) : St 2 σ i n (64 * t + (16 * l + e)) =
        T σ i (64 * t + (16 * l + e)) (stepWins 2 * n + 0) + T σ i (64 * t + (16 * l + e)) (stepWins 2 * n + 1) :=
      congrArg (· + _) (Nat.zero_add _)
    have s0 := St_le hp (i := 0) (by decide) hj hn
    have s1 := St_le hp (i := 1) (by decide) hj hn
    rw [hS] at s0 s1 ⊢
    rw [hS, vbyte_map2 _ _ _ he, BitVec.toNat_add, hx e he, hy e he, winByte_nibs, winByte_nibs]
    exact nib_add s0 s1
  show WP isa (.block (winA .x6 ++ (winA .x9 ++ ([.ldpq .v24 .v25 .x6 (32 * 0), .ldpq .v26 .v27 .x6 (32 * 1), .ldpq .v28 .v29 .x9 (32 * 0),
    .ldpq .v30 .v31 .x9 (32 * 1), .vop (.add .b16 .v24 .v24 .v28), .vop (.add .b16 .v25 .v25 .v29), .vop (.add .b16 .v26 .v26 .v30),
    .vop (.add .b16 .v27 .v27 .v31)] : List Instr)))) s _
  rw [WP.block_append_iff]
  refine WP.mono (winA_ok hp k0 (.inl rfl) h hs) fun s1 ⟨a1, b1, g1⟩ => ?_
  have e1 := envOf g1.gv h
  rw [WP.block_append_iff]
  refine WP.mono (winA_ok hp k1 (.inr rfl) e1 b1) fun s2 ⟨a2, b2, g2⟩ => ?_
  have e2 := envOf g2.gv e1
  have a1' : s2.gpr .x6 = _ := (g2.get .x6).trans a1
  refine ldw_ok hp ht k0 (j := 0) (by decide) (by decide) e2 a1' fun s3 h3 l0 l1 => ?_
  have e3 := envOf (chgGv h3) e2
  refine ldw_ok hp ht k0 (j := 1) (by decide) (by decide) e3 (by rw [h3.gpr, a1']) fun s4 h4 l2 l3 => ?_
  have e4 := envOf (chgGv h4) e3
  refine ldw_ok hp ht k1 (j := 0) (by decide) (by decide) e4 (by rw [h4.gpr, h3.gpr, a2]) fun s5 h5 m0 m1 => ?_
  have e5 := envOf (chgGv h5) e4
  refine ldw_ok hp ht k1 (j := 1) (by decide) (by decide) e5 (by rw [h5.gpr, h4.gpr, h3.gpr, a2]) fun s6 h6 m2 m3 => ?_
  rw [← h4.get .v24, ← h5.get .v24, ← h6.get .v24] at l0
  rw [← h4.get .v25, ← h5.get .v25, ← h6.get .v25] at l1
  rw [← h5.get .v26, ← h6.get .v26] at l2
  rw [← h5.get .v27, ← h6.get .v27] at l3
  rw [← h6.get .v28] at m0
  rw [← h6.get .v29] at m1
  refine wp_vop rfl fun s7 h7 => wp_vop rfl fun s8 h8 => wp_vop rfl fun s9 h9 => wp_vop rfl fun s10 h10 => WP.block_nil ⟨fun l hl => ?_, ?_, ?_⟩
  · rcases cases4 hl with rfl | rfl | rfl | rfl
    · show ∀ e < 16, (vbyte (s10.v .v24) e).toNat = _
      rw [h10.get .v24, h9.get .v24, h8.get .v24, h7.v]
      exact key hl l0 m0
    · show ∀ e < 16, (vbyte (s10.v .v25) e).toNat = _
      rw [h10.get .v25, h9.get .v25, h8.v, h7.get .v25, h7.get .v29]
      exact key hl l1 m1
    · show ∀ e < 16, (vbyte (s10.v .v26) e).toNat = _
      rw [h10.get .v26, h9.v, h8.get .v26, h8.get .v30, h7.get .v26, h7.get .v30]
      exact key hl l2 m2
    · show ∀ e < 16, (vbyte (s10.v .v27) e).toNat = _
      rw [h10.v, h9.get .v27, h9.get .v31, h8.get .v27, h8.get .v31, h7.get .v27, h7.get .v31]
      exact key hl l3 m3
  · rw [h10.gpr, h9.gpr, h8.gpr, h7.gpr, h6.gpr, h5.gpr, h4.gpr, h3.gpr, b2]; rfl
  · exact (((((((((g1.gv.trans g2.gv).trans (chgGv h3)).trans (chgGv h4)).trans (chgGv h5)).trans (chgGv h6)).trans (chgGv h7.chg)).trans
      (chgGv h8.chg)).trans (chgGv h9.chg)).trans (chgGv h10.chg)).mono

/-- The bytes of a step. -/
theorem fetch_ok (hη : η = 2 ∨ η = 4) (ht : 64 * t + 64 ≤ 256) {n : Nat} (hn : n < stp σ) {s : State} (h : Env η σ t v s)
    (hs : s.gpr .x1 = coeffAddr (wA σ) (stepWins η * n)) : WP isa (.block (fetch η)) s (Fe η σ t n s) := by
  rcases hη with rfl | rfl
  · exact fetch2_ok hp ht hn h hs
  · exact fetch4_ok hp ht hn h hs

omit hp in
theorem win_regs : ∀ k < 4, rG k ∉ [VReg.v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] ∧ rH k ∉ [VReg.v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] := by
  decide

omit hp in
theorem win_regs0 : ∀ k < 8, rT 0 k ∉ [VReg.v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] ++ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] := by decide

/-- A step added. -/
theorem win_ok (hη : η = 2 ∨ η = 4) (ht : 64 * t + 64 ≤ 256) {n g m : Nat} (hm : m < g) (hn : n + g ≤ stp σ) (hg : g ≤ grp σ) {s : State}
    (h : Wi η σ t v n g m s) :
    WP isa (.block (win η)) s fun s' => Wi η σ t v n g (m + 1) s' ∧ s'.gpr .x7 = s.gpr .x7 - BitVec.ofNat 64 1 := by
  have hi : n + m < stp σ := by omega_using [hm, hn]
  have hg17 := (pp hp).group17
  rw [win, WP.block_append_iff]
  refine WP.mono (fetch_ok hp hη ht hi h.env h.x1) fun s1 ⟨f1, b1, g1⟩ => ?_
  rw [adds, WP.block_append_iff]
  refine WP.mono (adds_ok (A := D η σ 0 n m) (B := D η σ 1 n m) (C := St η σ 0 (n + m)) (D := St η σ 1 (n + m))
    (fun j hj => St_le hp (by decide) hj hi) (fun j hj => ?_) ht (fun k hk => (h.bytes k hk).keep ?_) f1 4 (Nat.le_refl 4))
    fun s2 ⟨h2, _, o2⟩ => ?_
  · rw [← D_succ]
    exact Nat.le_trans (D_le hp (by decide) hj (by omega_using [hi])) (by omega_using [hm, hg, hg17])
  · exact ⟨g1.v _ (win_regs k hk).1, g1.v _ (win_regs k hk).2⟩
  · refine WP.mono (sub1_ok .x7 s2) fun s3 ⟨g3, r3⟩ => ?_
    have g := ((g1.trans (chgGv o2)).trans g3.gv)
    refine ⟨⟨envOf g h.env, (g.get .x8).trans h.x8, ?_, fun k hk => (h.sums k hk).keep (g.v _ (win_regs0 k hk)), by rw [g.mem]; exact h.sg,
      fun k hk => ?_⟩, ?_⟩
    · rw [g3.get .x1, o2.gpr, b1]; rfl
    · rw [show D η σ 0 n (m + 1) = _ from funext (D_succ 0 n m), show D η σ 1 n (m + 1) = _ from funext (D_succ 1 n m)]
      exact (h2 k hk).keep (by rw [g3.v]; exact ⟨rfl, rfl⟩)
    · rw [r3, o2.gpr, g1.get .x7]

theorem count_ok {n : Nat} (hn : n < stp σ) {s : State} (h : Gr η σ t v n s) :
    WP isa (.block count8) s fun s' => Wi η σ t v n (gs σ n) 0 s' ∧ s'.gpr .x7 = BitVec.ofNat 64 (gs σ n) := by
  have h61 := stp61 hp
  have hgs := gs_ok hp hn
  refine zeros_ok _ s fun s4 z g4 => ?_
  have e8 : (s4.gpr .x8).toNat = stp σ - n := by rw [g4.gpr, h.x8, BitVec.toNat_ofNat]; omega_using [h61]
  refine WP.mono (cnt_ok s4) fun s5 ⟨g5, r7, r8⟩ => ?_
  have r7 : s5.gpr .x7 = BitVec.ofNat 64 (gs σ n) := by rw [r7, e8, g4.gpr, h.env.x4]
  have hV : ∀ k < 8, rT 0 k ∉ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] := by decide
  have g := (chgGv g4).trans g5.gv
  refine ⟨⟨envOf g h.env, ?_, (g.get .x1).trans h.x1, fun k hk => (h.sums 0 (by decide) k hk).keep (g.v _ (hV k hk)), by rw [g.mem]; exact h.sg,
    fun k hk w hw => ?_⟩, r7⟩
  · apply BitVec.eq_of_toNat_eq
    rw [r8, r7, BitVec.toNat_sub, e8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [h61, hgs]
  · have d0 (i j : Nat) : D η σ i n 0 j = 0 := by unfold D; rw [Nat.mul_zero]; rfl
    rw [g5.v, z _ (regs_GH8 k hk).1, z _ (regs_GH8 k hk).2, vbyte_zero, d0, d0]; exact ⟨rfl, rfl⟩

include ht in
/-- Where the sums of the second polynomial wait. -/
theorem sA_in {s : State} (h : Env η σ t v s) : (∀ k < 8, InRegions s.wr (sA σ t + BitVec.ofNat 64 (16 * k)) 16) := fun k hk =>
  ⟨⟨fA σ, 2048⟩, by rw [h.wr, hp.2.1]; exact List.mem_singleton_self _, by
    rw [sA_eq, Offset.add_add]; exact Offset.contains_base (fA σ) (by omega_using [ht, hk]) (by omega_using [ht, hk])⟩

include ht in
theorem sA_in' {s : State} (h : Env η σ t v s) : (∀ k < 8, InRegions (s.rd ++ s.wr) (sA σ t + BitVec.ofNat 64 (16 * k)) 16) := fun k hk => by
  obtain ⟨r, hr, hc⟩ := sA_in hp ht h k hk
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem flushes_ok (ht : 64 * t + 64 ≤ 256) {n g : Nat} (hng : n + g ≤ stp σ) (hgg : g ≤ grp σ) {s : State} (h : Wi η σ t v n g g s) :
    WP isa (.block flushes) s (Gr η σ t v (n + g)) := by
  have hg17 := (pp hp).group17
  rw [flushes, WP.block_append_iff]
  refine WP.mono (ld8_ok (i := 1) (by decide) h.env.x11 (sA_in' hp ht h.env) h.sg 4 (Nat.le_refl 4)) fun s1 ⟨w1, c1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (flush_m (X := fun i => X η σ i n) (A := fun i => D η σ i n g) ht
    (fun i hi j hj => Nat.le_trans (D_le hp hi hj hng) (by omega_using [hgg, hg17])) (fun i hi j hj => X_le hp hi hj (by omega_using [hng]))
    (fun k hk => (h.bytes k hk).keep ⟨c1.v _ (rGH_not k hk).1, c1.v _ (rGH_not k hk).2.1⟩) (fun i hi l hl => ?_) 4 (Nat.le_refl 4))
    fun s2 ⟨w2, _, c2⟩ => ?_
  · rcases cases2 hi with rfl | rfl
    · exact (h.sums l hl).keep (c1.v _ (rT_not1 l hl))
    · exact w1 l (by omega_using [hl])
  have e1 := envOf (chgGv c1) h.env
  have e2 := envOf (chgGv c2) e1
  have wf : ∀ i < 2, ∀ l < 8, Wo (X η σ i (n + g)) (64 * t) i l s2 := fun i hi l hl => (w2 i hi l hl).congr fun w hw => by
    rw [ite_eq_left (by omega_using [hl, hw])]; exact X_add i n g _
  refine WP.mono (st8_ok (i := 1) (by decide) e2.x11 (sA_in hp ht e2) (wf 1 (by decide)) 4 (Nat.le_refl 4)) fun s3 p3 => ?_
  refine ⟨e2.stage ht p3.fr p3.gpr p3.rd p3.wr p3.sp, by rw [p3.gpr, c2.gpr, c1.gpr, h.x8], by rw [p3.gpr, c2.gpr, c1.gpr, h.x1],
    fun i hi k hk => ?_, p3.hw⟩
  intro w hw; rw [p3.v]; exact wf i hi k hk w hw

/-- A group of steps added. -/
theorem group_ok (hη : η = 2 ∨ η = 4) (ht : 64 * t + 64 ≤ 256) {n : Nat} (hn : n < stp σ) {s : State} (h : Gr η σ t v n s) :
    WP isa (group η) s (Gr η σ t v (n + gs σ n)) := by
  have h61 := stp61 hp
  obtain ⟨hg, hng, hgg⟩ := gs_ok hp hn
  exact WP.seq (WP.mono (count_ok hp hn h) fun s1 ⟨h1, r1⟩ => WP.seq (WP.mono (wp_countdown (cnt := .x7) (by omega_using [h61, hng]) hg
    (fun m s => Wi η σ t v n (gs σ n) m s) (fun m hm s h _ => win_ok hp hη ht hm hng hgg h) h1 r1) fun s2 h2 => flushes_ok hp ht hng hgg h2))

/-- All the windows added. -/
theorem groups_ok (hη : η = 2 ∨ η = 4) (ht : 64 * t + 64 ≤ 256) {s : State} (h : Gr η σ t v 0 s) :
    WP isa (.loop (group η) (.nonzero .x .x8)) s (Gr η σ t v (stp σ)) := by
  have h61 := stp61 hp
  refine WP.loop (M := isa) (fun k s => ∃ n, k = stp σ - n ∧ n < stp σ ∧ Gr η σ t v n s) ?_ (stp σ) s ⟨0, rfl, (pp hp).steps0, h⟩
  rintro k s ⟨n, rfl, hn, hs⟩
  refine WP.mono (group_ok hp hη ht hn hs) fun s' h' => ?_
  obtain ⟨hg, hng, _⟩ := gs_ok hp hn
  generalize gs σ n = g at h' hg hng
  have hev := eval_cnt (show stp σ - (n + g) < 2 ^ 64 by omega_using [h61]) h'.x8
  by_cases he : n + g = stp σ
  · exact .inl ⟨by rw [hev, he, Nat.sub_self]; rfl, he ▸ h'⟩
  · exact .inr ⟨by rw [hev, decide_eq_false (by omega_using [hng, he])]; rfl, stp σ - (n + g), by omega_using [hg, hn], n + g, rfl,
      by omega_using [hng, he], h'⟩

include ht in
/-- 128 bytes of what the sums start from. -/
theorem base_sg {s : State} (h : Env η σ t v s) (i : Nat) :
    (∀ k < 8, InRegions (s.rd ++ s.wr) (s.gpr .x5 + BitVec.ofNat 64 (16 * k)) 16) ∧ Sg (X η σ i 0) (64 * t) (s.gpr .x5) s.mem := by
  have ad (k : Nat) : s.gpr .x5 + BitVec.ofNat 64 (16 * k) = bA σ + BitVec.ofNat 64 (2 * (64 * t + 8 * k)) := by
    rw [h.x5, Offset.add_add]; exact congrArg (bA σ + BitVec.ofNat 64 ·) (by omega_using [])
  have hc (k : Nat) (hk : k < 8) : (⟨bA σ, 512⟩ : Region).Contains (bA σ + BitVec.ofNat 64 (2 * (64 * t + 8 * k))) 16 :=
    Offset.contains_base (bA σ) (by omega_using [ht, hk]) (by omega_using [ht, hk])
  have x0 (j : Nat) : X η σ i 0 j = (halfAt σ.mem (bA σ) j).toNat := by unfold X; rw [Nat.mul_zero]; rfl
  refine ⟨fun k hk => ⟨⟨bA σ, 512⟩, by rw [h.rd, hp.1]; simp, by rw [ad]; exact hc k hk⟩, fun k hk w hw => ?_⟩
  rw [ad, h.fr.read (hc k hk) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.1.symm) (by decide),
    MlKem.AArch64.vhalf_read_coeff _ _ _ hw, Nat.add_assoc, x0]
  rfl

theorem start_ok (ht : 64 * t + 64 ≤ 256) {s : State} (h : Env η σ t v s) (hs : s.gpr .x1 = wA σ) :
    WP isa (.block start) s (Gr η σ t v 0) := by
  obtain ⟨i5, b0⟩ := base_sg hp ht h 0
  obtain ⟨-, b1⟩ := base_sg hp ht h 1
  rw [start, WP.block_append_iff]
  refine WP.mono (ld8_ok (i := 0) (by decide) rfl i5 b0 4 (Nat.le_refl 4)) fun s1 ⟨w1, c1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ld8_ok (i := 1) (p := .x5) (a := s.gpr .x5) (X := X η σ 1 0) (c0 := 64 * t) (by decide) (by rw [c1.gpr]) (by rw [c1.rd, c1.wr]; exact i5) (by rw [c1.mem]; exact b1) 4 (Nat.le_refl 4))
    fun s2 ⟨w2, c2⟩ => ?_
  have e2 := envOf ((chgGv c1).trans (chgGv c2)) h
  rw [WP.block_append_iff]
  refine WP.mono (st8_ok (i := 1) (by decide) e2.x11 (sA_in hp ht e2) w2 4 (Nat.le_refl 4)) fun s3 p3 => ?_
  refine WP.mono (mov8_ok s3) fun s4 ⟨g4, r4⟩ => ?_
  have e3 := e2.stage ht p3.fr p3.gpr p3.rd p3.wr p3.sp
  refine ⟨envOf g4.gv e3, ?_, ?_, fun i hi k hk => ?_, by rw [g4.mem]; exact p3.hw⟩
  · rw [r4, p3.gpr, c2.gpr, c1.gpr, h.x3, Nat.sub_zero, stp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [g4.get .x1, p3.gpr, c2.gpr, c1.gpr, hs, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  · have e : s4.v = s2.v := by rw [g4.v, p3.v]
    rcases cases2 hi with rfl | rfl
    · exact ((w1 k hk).keep (c2.v _ (rT_not1 k hk))).keep (by rw [e])
    · exact (w2 k hk).keep (by rw [e])

omit hp in
theorem cst_ok (s : State) : WP isa (.block cst) s fun s' => Cn s' ∧ Gv [.x9] [.v2, .v3] s s' := by
  rw [cst, show ([.movz .w .x9 4096 0, .vop (.dup .s4 .v2 .x9), .vop (.movi0 .v3)] : List Instr) =
    [.movz .w .x9 4096 0] ++ [.vop (.dup .s4 .v2 .x9), .vop (.movi0 .v3)] from rfl, WP.block_append_iff]
  refine WP.mono (VG.Proof.MlDsa.AArch64.Optimized.Small.mv_ok s) fun s0 ⟨g0, r0⟩ => ?_
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => WP.block_nil ⟨⟨fun e he => ?_, by rw [h2.v]⟩, (g0.gv.trans ((chgGv h1.chg).trans (chgGv h2.chg)))⟩
  rw [h2.get .v2, h1.v, MlKem.AArch64.vword_dup_s4 _ he, r0]; rfl

theorem store_ok (hη : η = 2 ∨ η = 4) (ht : 64 * t + 64 ≤ 256) {s : State} (h : Gr η σ t v (stp σ) s) :
    WP isa (.block (store η)) s fun s' => Env η σ (t + 1) (v - BitVec.ofNat 64 1) s' ∧ s'.gpr .x1 = wA σ := by
  have hs (i : Nat) (hi : i < 2) : Region.Sub (pR (fI σ i)) ⟨fA σ, 2048⟩ := by
    rcases cases2 hi with rfl | rfl <;> exact Offset.sub_base (fA σ) (by decide)
  have hw (i : Nat) (hi : i < 2) (s' : State) (e : s'.wr = s.wr) (a : Addr) (ha : (pR (fI σ i)).Contains a 16) : InRegions s'.wr a 16 :=
    ⟨⟨fA σ, 2048⟩, by rw [e, h.env.wr, hp.2.1]; exact List.mem_singleton_self _, contains_in (by omega_using [hi]) (by decide) ha⟩
  have hd : (pR (fI σ 0)).Disjoint (pR (fI σ 1)) := Offset.disjoint (fA σ) (by decide) (by decide) (by decide)
  rw [store, WP.block_append_iff]
  refine WP.mono (cst_ok s) fun s2 ⟨c2, g2⟩ => ?_
  have hr : ∀ i < 2, ∀ k < 8, rT i k ∉ [VReg.v2, .v3] := fun i hi k hk => (rT_cn i hi k hk).2.2
  rw [WP.block_append_iff]
  refine WP.mono (fins_ok (f := fI σ 0) (by decide) ht c2 (by rw [g2.get .x0, h.env.x0]) (hw 0 (by decide) s2 g2.wr)
    (fun k hk => (h.sums 0 (by decide) k hk).keep (g2.v _ (hr 0 (by decide) k hk))) 8 (Nat.le_refl 8)) fun s3 p3 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (fins_ok (f := fI σ 1) (by decide) ht (c2.keep (p3.v _ (by decide)) (p3.v _ (by decide)))
    (by rw [p3.gpr, g2.get .x11, h.env.x11])
    (hw 1 (by decide) s3 (p3.wr.trans g2.wr))
    (fun k hk => ((h.sums 1 (by decide) k hk).keep (g2.v _ (hr 1 (by decide) k hk))).keep (p3.v _ (rT_cn 1 (by decide) k hk).2.1)) 8
    (Nat.le_refl 8)) fun s4 p4 => ?_
  refine WP.mono (next_ok hη s4) fun s5 ⟨g5, i1, i2, i5, i0, i11, i10⟩ => ?_
  have g4 : ∀ r, r ≠ .x9 → s4.gpr r = s.gpr r := fun r hr => by
    rw [p4.gpr, p3.gpr, g2.gpr r (by simp only [List.mem_singleton]; exact hr)]
  have c0 (j : Nat) (hj : j < 256) : coeffAt s4.mem (fI σ 0) j = coeffAt s3.mem (fI σ 0) j :=
    coeffAt_frame p4.fr (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) hj
  have c1 (j : Nat) (hj : j < 256) : coeffAt s3.mem (fI σ 1) j = coeffAt s2.mem (fI σ 1) j :=
    coeffAt_frame p3.fr (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd.symm) hj
  have ca (i : Nat) : coeffAddr (fI σ i) (64 * t) + BitVec.ofNat 64 256 = coeffAddr (fI σ i) (64 * (t + 1)) := coeffAddr_add _ (64 * t) 64
  refine ⟨⟨by rw [i0, g4 _ (by decide), h.env.x0, ca], by rw [i11, g4 _ (by decide), h.env.x11, sA, sA, ca],
    ?_, by rw [g5.get .x3, g4 _ (by decide), h.env.x3], by rw [g5.get .x4, g4 _ (by decide), h.env.x4], ?_,
    by rw [i10, g4 _ (by decide), h.env.x10], fun i hi j hj => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [i2, g4 _ (by decide), h.env.x2, Offset.add_add, Nat.mul_succ]
  · rw [i5, g4 _ (by decide), h.env.x5, Offset.add_add]
    exact congrArg (bA σ + BitVec.ofNat 64 ·) (by omega_using [])
  · have hj' : j < 256 := by omega_using [hj, ht]
    rw [g5.mem]
    rcases cases2 hi with rfl | rfl
    · rw [c0 j hj']
      by_cases e : j < 64 * t
      · rw [p3.ne j hj' (.inl e), g2.mem, h.env.co 0 hi j e]
      · exact p3.co j hj' (by omega_using [e]) (by omega_using [hj])
    · by_cases e : j < 64 * t
      · rw [p4.ne j hj' (.inl e), c1 j hj', g2.mem, h.env.co 1 hi j e]
      · exact p4.co j hj' (by omega_using [e]) (by omega_using [hj])
  · rw [g5.mem]
    exact (h.env.fr.trans (by rw [← g2.mem]; exact Frame.refl _ _)).trans
      ((p3.fr.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hs 0 (by decide)⟩).trans
      (p4.fr.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hs 1 (by decide)⟩))
  · exact g5.rd.trans (p4.rd.trans (p3.rd.trans (g2.rd.trans h.env.rd)))
  · exact g5.wr.trans (p4.wr.trans (p3.wr.trans (g2.wr.trans h.env.wr)))
  · exact g5.sp.trans (p4.sp.trans (p3.sp.trans (g2.sp.trans h.env.sp)))
  · rw [i1, g4 _ (by decide), g4 _ (by decide), h.x1, h.env.x3, coeffAddr]
    have : σ.gpr .x3 <<< (if η = 2 then 3 else 2) = BitVec.ofNat 64 (4 * (stepWins η * stp σ)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
      rcases hη with rfl | rfl
      · exact congrArg (· % 2 ^ 64) (Nat.mul_assoc 4 2 (stp σ))
      · exact congrArg (· % 2 ^ 64) (Nat.mul_assoc 4 1 (stp σ))
    rw [this, BitVec.add_sub_cancel]

/-- A pass. -/
theorem pass_ok (hη : η = 2 ∨ η = 4) (ht : 64 * t + 64 ≤ 256) {s : State} (h : Env η σ t v s) (hs : s.gpr .x1 = wA σ) :
    WP isa (pass η) s fun s' => Env η σ (t + 1) (v - BitVec.ofNat 64 1) s' ∧ s'.gpr .x1 = wA σ :=
  WP.seq (WP.mono (start_ok hp ht h hs) fun _ h2 => WP.seq (WP.mono (groups_ok hp hη ht h2) fun _ h3 => store_ok hp hη ht h3))

end

/-- Before pass `i`. -/
abbrev Ps (η i : Nat) (σ s : State) : Prop := Env η σ i (s.gpr .x10) s ∧ s.gpr .x1 = wA σ

theorem mv4_ok (s : State) : WP isa (.block [.addImm .x .x11 .x0 1024, .movz .x .x10 4 0]) s fun s' => Gp [.x11, .x10] s s' ∧
    s'.gpr .x11 = s.gpr .x0 + BitVec.ofNat 64 1024 ∧ s'.gpr .x10 = BitVec.ofNat 64 4 := by
  arun
  gpd

theorem init_ok (s : State) :
    WP isa (.block [.addImm .x .x11 .x0 1024, .movz .x .x10 4 0]) s fun s' => Ps η 0 s s' ∧ s'.gpr .x10 = BitVec.ofNat 64 4 :=
  WP.mono (mv4_ok s) fun s3 ⟨g, r11, r10⟩ => by
    refine ⟨⟨⟨?_, ?_, ?_, g.get .x3, g.get .x4, ?_, rfl, fun i _ j hj => absurd hj (Nat.not_lt_zero _), ?_, g.rd, g.wr, g.sp⟩, g.get .x1⟩, r10⟩
    · rw [g.get .x0]; exact ((BitVec.add_zero _).trans (BitVec.add_zero _)).symm
    · rw [r11, sA, fI, coeffAddr]; exact (BitVec.add_zero _).symm
    · rw [g.get .x2]; exact (BitVec.add_zero _).symm
    · rw [g.get .x5]; exact (BitVec.add_zero _).symm
    · rw [g.mem]; exact Frame.refl _ _

theorem passI_ok (hη : η = 2 ∨ η = 4) {σ : State} (hs : (swK η).pre σ) {i : Nat} (hi : i < 4) {u : State} (hu : Ps η i σ u) :
    WP isa (pass η) u fun u' => Ps η (i + 1) σ u' ∧ u'.gpr .x10 = u.gpr .x10 - BitVec.ofNat 64 1 :=
  WP.mono (pass_ok hs hη (by omega_using [hi]) hu.1 hu.2) fun u' ⟨h', i'⟩ => ⟨⟨by rw [h'.x10]; exact h', i'⟩, h'.x10⟩

theorem correct (hη : η = 2 ∨ η = 4) (s : State) (hs : (swK η).pre s) :
    ∃ t s', Exec isa (sumWindows η) s t s' ∧ abiPreserved s s' ∧ (swK η).post s s' := by
  have hW : WP isa (sumWindows η) s (Ps η 4 s) := WP.seq (WP.mono (init_ok s) fun s1 ⟨h1, r1⟩ =>
    wp_countdown (cnt := .x10) (by decide) (by decide) (fun i u => Ps η i s u) (fun i hi u hu _ => passI_ok hη hs hi hu) h1 r1)
  obtain ⟨t, s', he, h⟩ := hW
  refine ⟨t, s', he, ?_, fun i hi j hj => h.1.co i hi j hj⟩
  rcases hη with rfl | rfl <;> exact VG.Proof.MlKem.AArch64.abi_of rfl (by decide +kernel) he (by decide +kernel)

/-! ## Constant time -/

theorem relStart {Pre : State → Prop} {Pub Q : State → State → Prop} {c : Prog isa} (h : RelCT isa (Rel2 Pre Pub fun σ s => s = σ) c Q) :
    ConstantTime isa Pre Pub c :=
  RelCT.constantTime (RelCT.mono h (fun s₁ s₂ ⟨p₁, p₂, hp⟩ => ⟨s₁, s₂, p₁, p₂, hp, rfl, rfl⟩) fun _ _ h => h)

/-- A loop that counts down, from related runs: correctness gives the next invariant. -/
theorem relCount {Pre : State → Prop} {Pub : State → State → Prop} {body : Prog isa} {cnt : Reg} {N : Nat} (hN : N < 2 ^ 64) (hN0 : 0 < N)
    (Inv : Nat → State → State → Prop)
    (hw : ∀ i < N, ∀ σ s, Pre σ → Inv i σ s → WP isa body s fun s' => Inv (i + 1) σ s' ∧ s'.gpr cnt = s.gpr cnt - BitVec.ofNat 64 1)
    (ht : ∀ i < N, RelCT isa (Rel2 Pre Pub fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i)) body fun _ _ => True) :
    RelCT isa (Rel2 Pre Pub fun σ s => Inv 0 σ s ∧ s.gpr cnt = BitVec.ofNat 64 N) (.loop body (.nonzero .x cnt)) (Rel2 Pre Pub (Inv N)) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ i, (k = N - i ∧ i < N) ∧ Rel2 Pre Pub (fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i)) s₁ s₂)
    (fun k => RelCT.exists_ fun i => ?_) N) (fun s₁ s₂ h => ⟨0, ⟨rfl, hN0⟩, h⟩) fun _ _ h => h
  by_cases hi : k = N - i ∧ i < N
  swap
  · exact RelCT.of_false fun _ _ h => hi h.1
  obtain ⟨rfl, hi⟩ := hi
  refine RelCT.mono (relInv (I := fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i))
    (I' := fun σ s => Inv (i + 1) σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - (i + 1)))
    (fun σ s hp h => WP.mono (hw i hi σ s hp h.1) fun s' ⟨h', hc⟩ => ⟨h', ?_⟩)
    (ht i hi)) (fun _ _ h => h.2)
    fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, c₁⟩, h₂, c₂⟩ => ?_
  · rw [hc, h.2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hi]
  have hk : N - (i + 1) < 2 ^ 64 := by omega_using [hN]
  have ev (s : State) (h : s.gpr cnt = BitVec.ofNat 64 (N - (i + 1))) := eval_cnt hk h
  refine ⟨by rw [ev _ c₁, ev _ c₂], fun hc => ?_, fun hc => ?_⟩
  · rw [ev _ c₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : i + 1 = N := by omega_using [hc, hi]
    exact ⟨σ₁, σ₂, p₁, p₂, q, this ▸ h₁, this ▸ h₂⟩
  · rw [ev _ c₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨N - (i + 1), by omega_using [hi], i + 1, ⟨rfl, by omega_using [hc]⟩, σ₁, σ₂, p₁, p₂, q, ⟨h₁, c₁⟩, h₂, c₂⟩

/-- The preconditions, with `τ` steps, at most `γ` in a group. -/
def PreN (η τ γ : Nat) (σ : State) : Prop := (swK η).pre σ ∧ stp σ = τ ∧ grp σ = γ

abbrev RW (η τ γ : Nat) (I : State → State → Prop) : State → State → Prop := Rel2 (PreN η τ γ) (swK η).pub I

theorem off_pub {σ₁ σ₂ : State} (h : (swK η).pub σ₁ σ₂) {i : Nat} (hi : i < stepWins η * stp σ₁) : off σ₁ i = off σ₂ i := by
  have hi : i < stepWins η * (σ₁.gpr .x3).toNat := hi
  obtain ⟨_, h2, _, h4, _, _, _, hb⟩ := h
  rw [← h4, ← h2, Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  have hb := List.map_inj_left.mp hb
  refine congrArg BitVec.toNat ?_
  rw [coeffAt_eq, coeffAt_eq, ← show wA σ₁ = wA σ₂ from h2]
  refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
  rw [coeffAddr, Offset.add_add]
  exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))

section
variable (hη : η = 2 ∨ η = 4) {τ γ t : Nat} (ht : 64 * t + 64 ≤ 256) {v : BitVec 64}

/-- The code that loads an offset. -/
theorem winA_ct {P : State → State → Prop} {d : Reg} (hd : d = .x6 ∨ d = .x9)
    (h : ∀ x y, P x y → x.sp = y.sp ∧ x.gpr .x1 = y.gpr .x1) : RelCT isa P (.block (winA d)) fun _ _ => True := by
  have h' : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.x1], x.gpr r = y.gpr r := fun x y p =>
    ⟨(h x y p).1, fun r hr => by rw [List.mem_singleton.mp hr]; exact (h x y p).2⟩
  rcases hd with rfl | rfl
  · exact taintRel [.x1] h' (by taint_decide)
  · exact taintRel [.x1] h' (by taint_decide)

include hη in
theorem win_ct {n m : Nat} (hm : n + m < τ) (g : Nat) : RelCT isa (RW η τ γ fun σ s => Wi η σ t v n g m s) (.block (win η)) fun _ _ => True := by
  have spE {σ₁ σ₂ : State} (q : (swK η).pub σ₁ σ₂) : σ₁.sp = σ₂.sp := q.2.2.2.2.2.2.1
  rcases hη with rfl | rfl
  · show RelCT isa _ (.block (winA .x6 ++ (winA .x9 ++ ([.ldpq .v24 .v25 .x6 0, .ldpq .v26 .v27 .x6 32, .ldpq .v28 .v29 .x9 0,
      .ldpq .v30 .v31 .x9 32, .vop (.add .b16 .v24 .v24 .v28), .vop (.add .b16 .v25 .v25 .v29), .vop (.add .b16 .v26 .v26 .v30),
      .vop (.add .b16 .v27 .v27 .v31)] ++ (adds ++ [.subImm .x .x7 .x7 1]) : List Instr)))) _
    refine RelCT.block_append (RelCT.seq (relInv (I' := fun σ s => Env 2 σ t v s ∧ s.gpr .x1 = coeffAddr (wA σ) (2 * (n + m) + 1) ∧
        s.gpr .x6 = eA σ + BitVec.ofNat 64 (64 * t + off σ (2 * (n + m) + 0)))
      (fun σ s hp h => WP.mono (winA_ok hp.1 (step_lt (η := 2) (r := 0) (by rw [hp.2.1]; exact hm) (by decide)) (.inl rfl) h.env h.x1)
        fun s' h' => ⟨envOf h'.2.2.gv h.env, h'.2.1, h'.1⟩)
      (winA_ct (.inl rfl) fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.sp, h₂.env.sp, spE q], by rw [h₁.x1, h₂.x1, wA, wA, q.2.1]⟩))
      (RelCT.block_append (RelCT.seq (relInv (I' := fun σ s => s.sp = σ.sp ∧
          s.gpr .x6 = eA σ + BitVec.ofNat 64 (64 * t + off σ (2 * (n + m) + 0)) ∧
          s.gpr .x9 = eA σ + BitVec.ofNat 64 (64 * t + off σ (2 * (n + m) + 1)))
        (fun σ s hp h => WP.mono (winA_ok hp.1 (step_lt (η := 2) (r := 1) (by rw [hp.2.1]; exact hm) (by decide)) (.inr rfl) h.1 h.2.1)
          fun s' h' => ⟨h'.2.2.sp.trans h.1.sp, (h'.2.2.get .x6).trans h.2.2, h'.1⟩)
        (winA_ct (.inr rfl) fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.1.sp, h₂.1.sp, spE q], by rw [h₁.2.1, h₂.2.1, wA, wA, q.2.1]⟩))
        (taintRel [.x6, .x9] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.1, h₂.1, spE q], fun r hr => ?_⟩) (by taint_decide)))))
    have hw : stepWins 2 * stp σ₁ = 2 * τ := by rw [p₁.2.1]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.2.1, h₂.2.1, off_pub q (by rw [hw]; omega_using [hm]), eA, eA, q.2.2.1]
    · rw [h₁.2.2, h₂.2.2, off_pub q (by rw [hw]; omega_using [hm]), eA, eA, q.2.2.1]
  · show RelCT isa _ (.block (winA .x6 ++ ([.ldpq .v24 .v25 .x6 0, .ldpq .v26 .v27 .x6 32] ++ (adds ++ [.subImm .x .x7 .x7 1]) : List Instr))) _
    refine RelCT.block_append (RelCT.seq (relInv (I' := fun σ s => s.sp = σ.sp ∧
        s.gpr .x6 = eA σ + BitVec.ofNat 64 (64 * t + off σ (1 * (n + m) + 0)))
      (fun σ s hp h => WP.mono (winA_ok hp.1 (step_lt (η := 4) (r := 0) (by rw [hp.2.1]; exact hm) (by decide)) (.inl rfl) h.env h.x1)
        fun s' h' => ⟨h'.2.2.sp.trans h.env.sp, h'.1⟩)
      (winA_ct (.inl rfl) fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.sp, h₂.env.sp, spE q], by rw [h₁.x1, h₂.x1, wA, wA, q.2.1]⟩))
      (taintRel [.x6] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.1, h₂.1, spE q], fun r hr => ?_⟩) (by taint_decide)))
    have hw : stepWins 4 * stp σ₁ = 1 * τ := by rw [p₁.2.1]; rfl
    rw [List.mem_singleton.mp hr, h₁.2, h₂.2, off_pub q (by rw [hw]; omega_using [hm]), eA, eA, q.2.2.1]

include hη ht
theorem group_ct {n : Nat} (hn : n < τ) : RelCT isa (RW η τ γ fun σ s => Gr η σ t v n s) (group η)
    (RW η τ γ fun σ s => Gr η σ t v (n + min γ (τ - n)) s) := by
  by_cases h : 0 < min γ (τ - n) ∧ τ ≤ 61
  swap
  · refine RelCT.of_false fun _ _ ⟨σ₁, _, p₁, _⟩ => h ⟨?_, ?_⟩
    · have := (gs_ok p₁.1 (by rw [p₁.2.1]; exact hn)).1
      rwa [gs, p₁.2.1, p₁.2.2] at this
    · rw [← p₁.2.1]; exact stp61 p₁.1
  obtain ⟨hg, h61⟩ := h
  generalize hgg : min γ (τ - n) = g at hg
  have hng : n + g ≤ τ ∧ g ≤ γ := by omega_using [hgg, hn]
  refine RelCT.seq (relInv (I' := fun σ s => Wi η σ t v n g 0 s ∧ s.gpr .x7 = BitVec.ofNat 64 g)
    (fun σ s hp h => ?_) (taintRel [.x8, .x4] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.sp, h₂.env.sp, q.2.2.2.2.2.2.1], fun r hr => ?_⟩)
      (by taint_decide)))
    (RelCT.seq (relCount (by omega_using [h61, hng]) hg (fun m σ s => Wi η σ t v n g m s) (fun m hm σ s hp h => ?_) fun m hm => ?_)
      (relInv (fun σ s hp h => ?_) (taintRel [.x11] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.sp, h₂.env.sp, q.2.2.2.2.2.2.1],
        fun r hr => ?_⟩) (by taint_decide))))
  · have := count_ok hp.1 (by rw [hp.2.1]; exact hn) h
    rwa [gs, hp.2.1, hp.2.2, hgg] at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.x8, h₂.x8, p₁.2.1, p₂.2.1]
    · rw [h₁.env.x4, h₂.env.x4, q.2.2.2.2.1]
  · exact win_ok hp.1 hη ht hm (by rw [hp.2.1]; exact hng.1) (by rw [hp.2.2]; exact hng.2) h
  · exact RelCT.mono (win_ct hη (τ := τ) (γ := γ) (by omega_using [hm, hng]) g) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, q, h₁.1, h₂.1⟩)
      fun _ _ h => h
  · exact flushes_ok hp.1 ht (by rw [hp.2.1]; exact hng.1) (by rw [hp.2.2]; exact hng.2) h
  · rw [List.mem_singleton.mp hr, h₁.env.x11, h₂.env.x11, sA, sA, fI, fI, fA, fA, q.1]

theorem groups_ct (h0 : 0 < τ) : RelCT isa (RW η τ γ fun σ s => Gr η σ t v 0 s) (.loop (group η) (.nonzero .x .x8))
    (RW η τ γ fun σ s => Gr η σ t v τ s) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ n, (k = τ - n ∧ n < τ) ∧ RW η τ γ (fun σ s => Gr η σ t v n s) s₁ s₂)
    (fun k => RelCT.exists_ fun n => ?_) τ) (fun s₁ s₂ h => ⟨0, ⟨rfl, h0⟩, h⟩) fun _ _ h => h
  by_cases hn : k = τ - n ∧ n < τ
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  obtain ⟨rfl, hn⟩ := hn
  refine RelCT.mono (group_ct hη ht hn) (fun _ _ h => h.2) fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ?_
  have hg := (gs_ok p₁.1 (by rw [p₁.2.1]; exact hn)).1
  rw [gs, p₁.2.1, p₁.2.2] at hg
  have h61 := stp61 p₁.1
  rw [p₁.2.1] at h61
  generalize hgg : min γ (τ - n) = g at *
  have hng : n + g ≤ τ := by omega_using [hgg, hn]
  have e₁ := h₁.x8
  have e₂ := h₂.x8
  rw [p₁.2.1] at e₁
  rw [p₂.2.1] at e₂
  have hk : τ - (n + g) < 2 ^ 64 := by omega_using [h61]
  refine ⟨by rw [eval_cnt hk e₁, eval_cnt hk e₂], fun hc => ?_, fun hc => ?_⟩
  · rw [eval_cnt hk e₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : n + g = τ := by omega_using [hc, hng]
    rw [this] at h₁ h₂
    exact ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
  · rw [eval_cnt hk e₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨τ - (n + g), by omega_using [hg, hn], n + g, ⟨rfl, by omega_using [hc]⟩, σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩

theorem pass_ct (h0 : 0 < τ) : RelCT isa (RW η τ γ fun σ s => Env η σ t v s ∧ s.gpr .x1 = wA σ) (pass η) fun _ _ => True := by
  have hc : ∃ hc, (taint.check (AArch64.Taint.ofRegs [.x0, .x11]) (.block (store η)) hc).isSome = true := by
    rcases hη with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hc⟩ := hc
  refine RelCT.seq (relInv (fun σ s hp h => start_ok hp.1 ht h.1 h.2) (taintRel [.x5, .x11] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁.1.sp, h₂.1.sp, q.2.2.2.2.2.2.1], fun r hr => ?_⟩) (by taint_decide)))
    (RelCT.seq (groups_ct hη ht h0) (taintRel [.x0, .x11] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁.env.sp, h₂.env.sp, q.2.2.2.2.2.2.1], fun r hr => ?_⟩) hc))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.1.x5, h₂.1.x5, bA, bA, q.2.2.2.2.2.1]
    · rw [h₁.1.x11, h₂.1.x11, sA, sA, fI, fI, fA, fA, q.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.env.x0, h₂.env.x0, fI, fI, fA, fA, q.1]
    · rw [h₁.env.x11, h₂.env.x11, sA, sA, fI, fI, fA, fA, q.1]

end

theorem ct (hη : η = 2 ∨ η = 4) : ConstantTime isa (swK η).pre (swK η).pub (sumWindows η) := by
  refine relStart (Q := fun _ _ => True) (RelCT.mono (P := fun s₁ s₂ => ∃ τ, ∃ γ, (0 < τ ∧ RW η τ γ (fun σ s => s = σ) s₁ s₂))
    (RelCT.exists_ fun τ => RelCT.exists_ fun γ => ?_) (fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨stp σ₁, grp σ₁,
      (VG.Proof.MlDsa.AArch64.Optimized.Small.pp p₁).steps0,
      σ₁, σ₂, ⟨p₁, rfl, rfl⟩, ⟨p₂, by rw [stp, ← q.2.2.2.1], by rw [grp, ← q.2.2.2.2.1]⟩, q, h₁, h₂⟩) fun _ _ h => h)
  by_cases h0 : 0 < τ
  swap
  · exact RelCT.of_false fun _ _ h => h0 h.1
  refine RelCT.mono (P := RW η τ γ fun σ s => s = σ) ?_ (fun _ _ h => h.2) fun _ _ h => h
  refine RelCT.mono (RelCT.seq (relInv (fun σ s hp h => by rw [h]; exact init_ok (η := η) σ) (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁, h₂, q.2.2.2.2.2.2.1], fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)))
    (relCount (by decide) (by decide) (Ps η) (fun i hi σ s hp h => passI_ok hη hp.1 hi h) fun i hi => ?_)) (fun _ _ h => h) fun _ _ _ => trivial
  exact RelCT.mono (pass_ct hη (by omega_using [hi]) (v := BitVec.ofNat 64 (4 - i)) h0) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
    ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁.2 ▸ h₁.1.1, h₁.1.2⟩, ⟨h₂.2 ▸ h₂.1.1, h₂.1.2⟩⟩) fun _ _ h => h

/-- A state that satisfies the preconditions. -/
def sat : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 1 | .x4 => 1 | .x5 => 0x4000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x2000, 244⟩, ⟨0x3000, 1024⟩, ⟨0x4000, 512⟩]
  wr := [⟨0x1000, 2048⟩]

theorem sumWindows_verified (hη : η = 2 ∨ η = 4) : Verified AArch64.target (sumWindows η) (Proof.MlDsa.sumPairContract η AArch64.abi) :=
  Verified.of_correct (correct hη) (ct hη) {
    pre := by sig_implies_pre [Proof.MlDsa.sumPairContract, Proof.MlDsa.sumPairSig, swK, AArch64.abi, AArch64.argRegs]
    post := by sig_implies_post [Proof.MlDsa.sumPairContract, Proof.MlDsa.sumPairSig, swK, AArch64.abi, AArch64.argRegs]
    pub := by sig_implies_pub [Proof.MlDsa.sumPairContract, Proof.MlDsa.sumPairSig, swK, AArch64.abi, AArch64.argRegs]
    sat := by
      refine ⟨sat, ?_⟩
      sig_pre [Proof.MlDsa.sumPairContract, Proof.MlDsa.sumPairSig, swK, AArch64.abi, AArch64.argRegs]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨by decide, by rcases hη with rfl | rfl <;> decide, by decide, by decide,
            fun _ _ => by simp only [coeffAt, Mem.readW, Proof.MlDsa.Round.read_zero]; decide,
            fun _ _ h _ => by
              show stepWins η * nib h 0 ≤ 15
              rw [show nib h 0 = 0 by unfold nib; split <;> rfl, Nat.mul_zero]; decide,
            fun _ _ => by simp only [halfAt, Mem.readW, Proof.MlDsa.Round.read_zero]; decide⟩ }

/-! ## `vg_mldsa_windows`

What the bytes are: `sg c` is a coefficient (`0`, `1` or `q - 1`) as a signed byte, and `ng c` is -1 for `q - 1`. -/

open VG.Proof.MlDsa (winOffs ChalAt pairWindowsContract pairWindowsSig flips)
open VG.Proof.MlDsa.SmallBits hiding ifp ifn
open VG.Proof.MlDsa.SmallBits (ifp ifn)
open VG.Spec.MlDsa (q)

/-- 16 sums of every 16th byte together. -/
theorem sum_lanes (f : Nat → BitVec 8) : ∀ h, sumB (fun e => sumB (fun k => f (16 * k + e)) h) 16 = sumB f (16 * h)
  | 0 => rfl
  | h + 1 => by
    rw [Nat.mul_succ, sumB_add, ← sum_lanes f h, ← sumB_map2]; rfl

/-- The bits that `gather` adds up. -/
def bitB (b : Bool) (t : Nat) : BitVec 8 := if b then BitVec.ofNat 8 (2 ^ t) else 0

theorem bits8 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ i < 8,
    ((bitB b0 0 + bitB b1 1 + (bitB b2 2 + bitB b3 3)) + (bitB b4 4 + bitB b5 5 + (bitB b6 6 + bitB b7 7))).getLsbD i =
      [b0, b1, b2, b3, b4, b5, b6, b7].getD i false := by decide

theorem getD8 (g : Nat → Bool) {i : Nat} (hi : i < 8) : [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7].getD i false = g i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega_using [hi]) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The bytes of a coefficient. -/
theorem co_bytes {x : BitVec 32} (hx : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = q - 1) :
    ((x.extractLsb' 0 16).extractLsb' 8 8).sshiftRight 7 - (x.extractLsb' 0 16).extractLsb' 0 8 = (if x ≠ 0 then 255 else 0 : BitVec 8) ∧
    ((x.extractLsb' 0 16).extractLsb' 0 8) + ((x.extractLsb' 0 16).extractLsb' 8 8).sshiftRight 7 = sg x.toNat ∧
    ((x.extractLsb' 0 16).extractLsb' 8 8).sshiftRight 7 = ng x.toNat := by
  have e : x = 0 ∨ x = 1 ∨ x = 8380416 := by
    rcases hx with h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq h))
  rcases e with rfl | rfl | rfl <;> decide

/-! ### 16 coefficients -/

theorem vbyte_ext0 {x : BitVec 128} {n : Nat} (hn : 0 < n ∧ n < 16) {e : Nat} (he : e < 16) :
    vbyte (((x ++ (0 : BitVec 128)) >>> ((16 - n) * 8)).extractLsb' 0 128) e = if e < n then 0 else vbyte x (e - n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [vbyte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    Nat.zero_add, decide_eq_true (show 8 * e + i < 128 by omega_using [he, hi])]
  by_cases c : e < n
  · rw [ite_eq_left c, ite_eq_left (by omega_using [c, hn, hi]), show ∀ i, (0 : BitVec 128).getLsbD i = false from fun _ => BitVec.getLsbD_zero]; exact BitVec.getLsbD_zero.symm
  · rw [ite_eq_right c, ite_eq_right (by omega_using [c, hn, hi]), BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    exact congrArg _ (by omega_using [c, hn])

/-- `prefixes n`. -/
theorem prefixes_ok {n : Nat} (hn : 0 < n ∧ n < 16) {f : Nat → BitVec 8} {s : State} (h7 : s.v .v7 = 0) (h : ∀ e < 16, vbyte (s.v .v0) e = f e) :
    WP isa (.block (prefixes n)) s fun s' => (∀ e < 16, vbyte (s'.v .v0) e = pf n f e) ∧ VChg [.v1, .v0] s s' := by
  have he : (VOp.ext .v1 .v7 .v0 (16 - n)).eval s = some (.v1, ((s.v .v0 ++ s.v .v7) >>> ((16 - n) * 8)).extractLsb' 0 128) := by
    simp only [VOp.eval]; rw [ite_eq_left (show 16 - n < 16 by omega_using [hn])]
  refine wp_vop he fun s1 h1 => wp_vop rfl fun s2 h2 => WP.block_nil ⟨fun e he => ?_, (h1.chg.trans h2.chg)⟩
  rw [h2.v, vbyte_map2 _ _ _ he, h1.get .v0, h1.v, h7, vbyte_ext0 hn he, h e he, pf]
  refine congrArg (f e + ·) ?_
  by_cases c : e < n
  · rw [ite_eq_left c, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right c, h _ (by omega_using [he])]

/-- The sums up to each byte. -/
theorem prefs_ok {f : Nat → BitVec 8} {s : State} (h7 : s.v .v7 = 0) (h : ∀ e < 16, vbyte (s.v .v0) e = f e) {is : List Instr} {Q : State → Prop}
    (K : ∀ s', (∀ e < 16, vbyte (s'.v .v0) e = sumB f (e + 1)) → VChg [.v0, .v1] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (prefixes 1 ++ (prefixes 2 ++ (prefixes 4 ++ (prefixes 8 ++ is))))) s Q := by
  rw [WP.block_append_iff]
  refine WP.mono (prefixes_ok (by decide) h7 h) fun s1 ⟨h1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (prefixes_ok (by decide) ((o1.v .v7 (by decide)).trans h7) h1) fun s2 ⟨h2, o2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (prefixes_ok (by decide) ((o2.v .v7 (by decide)).trans ((o1.v .v7 (by decide)).trans h7)) h2) fun s3 ⟨h3, o3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (prefixes_ok (by decide) ((o3.v .v7 (by decide)).trans ((o2.v .v7 (by decide)).trans ((o1.v .v7 (by decide)).trans h7))) h3) fun s4 ⟨h4, o4⟩ => ?_
  exact K s4 (fun e he => by rw [h4 e he, pf_all f e he]) (((o1.trans o2).trans o3).trans o4).mono

theorem vbyte_uzp (x y : BitVec 128) {e : Nat} (he : e < 16) :
    vbyte (VPermOp.uzp1.eval .b16 x y) e = (if e < 8 then vbyte x (2 * e) else vbyte y (2 * e - 16)) ∧
    vbyte (VPermOp.uzp2.eval .b16 x y) e = (if e < 8 then vbyte x (2 * e + 1) else vbyte y (2 * e + 1 - 16)) :=
  ⟨VG.Proof.Blowfish.AArch64.vbyte_uzp1 x y he, VG.Proof.Blowfish.AArch64.vbyte_uzp2 x y he⟩

/-- The lower halves of eight words. -/
theorem halves_ok {x y : BitVec 128} {c : Nat → BitVec 32} (hx : ∀ e < 4, vword x e = c e) (hy : ∀ e < 4, vword y e = c (4 + e)) {e : Nat} (he : e < 8) :
    vhalf (VPermOp.uzp1.eval .h8 x y) e = (c e).extractLsb' 0 16 := by
  rw [vhalf_perm_h8 _ _ _ he]
  show (if e < 4 then vhalf x (2 * e) else vhalf y (2 * e - 8)) = _
  by_cases h : e < 4
  · rw [ite_eq_left h, vhalf_vword, show 2 * e / 2 = e by omega_using [], show 2 * e % 2 = 0 by omega_using [], hx e h]
  · rw [ite_eq_right h, vhalf_vword, show (2 * e - 8) / 2 = e - 4 by omega_using [h], show (2 * e - 8) % 2 = 0 by omega_using [h], hy _ (by omega_using [he]),
      show 4 + (e - 4) = e by omega_using [h]]

/-- The bytes `o` of 16 halves. -/
theorem bytes_ok {x y : BitVec 128} {c : Nat → BitVec 32} (hx : ∀ e < 8, vhalf x e = (c e).extractLsb' 0 16)
    (hy : ∀ e < 8, vhalf y e = (c (8 + e)).extractLsb' 0 16) {e : Nat} (he : e < 16) :
    vbyte (VPermOp.uzp1.eval .b16 x y) e = ((c e).extractLsb' 0 16).extractLsb' 0 8 ∧
    vbyte (VPermOp.uzp2.eval .b16 x y) e = ((c e).extractLsb' 0 16).extractLsb' 8 8 := by
  rw [(vbyte_uzp x y he).1, (vbyte_uzp x y he).2]
  by_cases h : e < 8
  · rw [ite_eq_left h, ite_eq_left h, W1.vbyte_half, W1.vbyte_half, show 2 * e / 2 = e by omega_using [], show 2 * e % 2 = 0 by omega_using [],
      show (2 * e + 1) / 2 = e by omega_using [], show (2 * e + 1) % 2 = 1 by omega_using [], hx e h]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h, W1.vbyte_half, W1.vbyte_half, show (2 * e - 16) / 2 = e - 8 by omega_using [h], show (2 * e - 16) % 2 = 0 by omega_using [h],
      show (2 * e + 1 - 16) / 2 = e - 8 by omega_using [h], show (2 * e + 1 - 16) % 2 = 1 by omega_using [h], hy _ (by omega_using [he]),
      show 8 + (e - 8) = e by omega_using [h]]
    exact ⟨rfl, rfl⟩

/-- The registers `masks k` changes. -/
abbrev mkV (k : Nat) : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, rK k]

/-- `masks k`, with `c` the coefficients, `T` the sum up to them and `L` what `v2` holds. -/
theorem masks_ok {k : Nat} (hk : k < 4) {c : Nat → BitVec 32} (hc : ∀ e < 16, (c e).toNat = 0 ∨ (c e).toNat = 1 ∨ (c e).toNat = q - 1)
    {T : BitVec 8} {L : Nat → BitVec 8} {s : State} (h7 : s.v .v7 = 0) (h4 : ∀ e < 16, vbyte (s.v .v4) e = T) (h2 : ∀ e < 16, vbyte (s.v .v2) e = L e)
    (hr : ∀ l < 4, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (64 * k + 16 * l)) 16 ∧
      ∀ e < 4, vword (s.mem.read (s.gpr .x0 + BitVec.ofNat 64 (64 * k + 16 * l)) 16) e = c (4 * l + e))
    (hw : InRegions s.wr (s.gpr .x5 + BitVec.ofNat 64 (16 * k)) 16) :
    WP isa (.block (masks k)) s fun s' => ∃ x : BitVec 128,
      (∀ e < 16, vbyte x e = T + sumB (fun i => sg (c i).toNat) (e + 1)) ∧ s'.mem = s.mem.write (s.gpr .x5 + BitVec.ofNat 64 (16 * k)) 16 x ∧
      (∀ e < 16, vbyte (s'.v .v4) e = T + sumB (fun i => sg (c i).toNat) 16) ∧ (∀ e < 16, vbyte (s'.v .v2) e = L e + ng (c e).toNat) ∧
      (∀ e < 16, vbyte (s'.v (rK k)) e = if c e ≠ 0 then 255 else 0) ∧
      (∀ r, r ∉ mkV k → s'.v r = s.v r) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  have nK : ∀ k < 4, rK k ∉ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v7] := by decide
  have nK7 : ∀ k < 4, VReg.v7 ∉ mkV k := by decide
  have nK0 : ∀ k < 4, rK k ∉ [VReg.v0, .v1] := by decide
  have ne {r : VReg} (h : r ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v7]) : r ≠ rK k := fun e => nK k hk (e ▸ h)
  have ad (a b : Nat) : s.gpr .x0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = s.gpr .x0 + BitVec.ofNat 64 (a + b) := Offset.add_add ..
  obtain ⟨i0, r0⟩ := hr 0 (by decide)
  obtain ⟨i1, r1⟩ := hr 1 (by decide)
  obtain ⟨i2, r2⟩ := hr 2 (by decide)
  obtain ⟨i3, r3⟩ := hr 3 (by decide)
  rw [masks]
  refine wp_ldpq ⟨by decide, by omega_using [], by omega_using [hk]⟩ rfl i0 (by rw [ad]; exact i1) fun s1 h1 l0 l1 => ?_
  refine wp_ldpq (a := s.gpr .x0 + BitVec.ofNat 64 (64 * k + 16 * 2)) ⟨by decide, by omega_using [], by omega_using [hk]⟩ (by rw [h1.gpr]) (by rw [h1.rd, h1.wr]; exact i2)
    (by rw [ad, h1.rd, h1.wr]; exact i3) fun s2 g2 l3 l5 => ?_
  rw [ad] at l1 l5
  rw [h1.mem] at l3 l5
  refine wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 g4 => wp_vop rfl fun s5 h5 => wp_vop rfl fun s6 h6 => wp_vop rfl fun s7 g7 =>
    wp_vop rfl fun s8 h8 => wp_vop rfl fun s9 h9 => wp_vop rfl fun s10 h10 => ?_
  have hl : ∀ e < 8, vhalf (s4.v .v0) e = (c e).extractLsb' 0 16 := fun e he => by
    rw [g4.get .v0, h3.v]
    exact halves_ok (fun e he => by rw [g2.v .v0 (by decide), l0]; exact r0 e he |>.trans (congrArg c (Nat.zero_add _)))
      (fun e he => by rw [g2.v .v1 (by decide), l1]; exact r1 e he) he
  have hh : ∀ e < 8, vhalf (s4.v .v3) e = (c (8 + e)).extractLsb' 0 16 := fun e he => by
    rw [g4.v, h3.get .v3, h3.get .v5]
    exact halves_ok (c := fun e => c (8 + e)) (fun e he => by rw [l3]; exact r2 e he)
      (fun e he => by rw [l5]; exact (r3 e he).trans (congrArg c (by omega_using []))) he
  have b1 : ∀ e < 16, vbyte (s7.v .v1) e = ((c e).extractLsb' 0 16).extractLsb' 0 8 := fun e he => by
    rw [g7.get .v1, h6.get .v1, h5.v]; exact (bytes_ok hl hh he).1
  have b3 : ∀ e < 16, vbyte (s7.v .v3) e = (((c e).extractLsb' 0 16).extractLsb' 8 8).sshiftRight 7 := fun e he => by
    rw [g7.v, vbyte_map2 _ _ _ he, h6.v, h5.get .v0, h5.get .v3]; exact congrArg (BitVec.sshiftRight · 7) (bytes_ok hl hh he).2
  have cK : ∀ e < 16, vbyte (s8.v (rK k)) e = if c e ≠ 0 then 255 else 0 := fun e he => by
    rw [h8.v, vbyte_map2 _ _ _ he, b1 e he, b3 e he]; exact (co_bytes (hc e he)).1
  have c2 : ∀ e < 16, vbyte (s9.v .v2) e = L e + ng (c e).toNat := fun e he => by
    rw [h9.v, vbyte_map2 _ _ _ he, h8.other .v3 (ne (by decide)), b3 e he, (co_bytes (hc e he)).2.2, h8.other .v2 (ne (by decide)), g7.get .v2, h6.get .v2, h5.get .v2,
      g4.get .v2, h3.get .v2, g2.v .v2 (by decide), h1.v .v2 (by decide), h2 e he]
  have c0 : ∀ e < 16, vbyte (s10.v .v0) e = sg (c e).toNat := fun e he => by
    rw [h10.v, vbyte_map2 _ _ _ he, h9.get .v1, h9.get .v3, h8.other .v3 (ne (by decide)), h8.other .v1 (ne (by decide)), b3 e he, b1 e he]; exact (co_bytes (hc e he)).2.1
  have o8 {r : VReg} (h : r ∉ mkV k) : s10.v r = s.v r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨n0, n1, n2, n3, n4, n5, nk⟩ := h
    rw [h10.other r n0, h9.other r n2, h8.other r nk, g7.other r n3, h6.other r n3, h5.other r n1, g4.other r n3, h3.other r n0,
      g2.v r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨n3, n5⟩),
      h1.v r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨n0, n1⟩)]
  have m10 : s10.mem = s.mem := by rw [h10.mem, h9.mem, h8.mem, g7.mem, h6.mem, h5.mem, g4.mem, h3.mem, g2.mem, h1.mem]
  have p10 : s10.gpr = s.gpr := by rw [h10.gpr, h9.gpr, h8.gpr, g7.gpr, h6.gpr, h5.gpr, g4.gpr, h3.gpr, g2.gpr, h1.gpr]
  have d10 : s10.rd = s.rd := by rw [h10.rd, h9.rd, h8.rd, g7.rd, h6.rd, h5.rd, g4.rd, h3.rd, g2.rd, h1.rd]
  have w10 : s10.wr = s.wr := by rw [h10.wr, h9.wr, h8.wr, g7.wr, h6.wr, h5.wr, g4.wr, h3.wr, g2.wr, h1.wr]
  have q10 : s10.sp = s.sp := by rw [h10.sp, h9.sp, h8.sp, g7.sp, h6.sp, h5.sp, g4.sp, h3.sp, g2.sp, h1.sp]
  have v4 : s10.v .v4 = s.v .v4 := by
    rw [h10.get .v4, h9.get .v4, h8.other .v4 (ne (by decide)), g7.get .v4, h6.get .v4, h5.get .v4, g4.get .v4, h3.get .v4, g2.v .v4 (by decide), h1.v .v4 (by decide)]
  refine prefs_ok ((o8 (nK7 k hk)).trans h7) c0 fun s11 h11 o11 => ?_
  refine wp_vop rfl fun s12 h12 => ?_
  have x4 : ∀ e < 16, vbyte (s12.v .v4) e = T + sumB (fun i => sg (c i).toNat) (e + 1) := fun e he => by
    rw [h12.v, vbyte_map2 _ _ _ he, h11 e he, o11.v .v4 (by decide), v4, h4 e he]
  refine MlKem.AArch64.wp_strq (a := s.gpr .x5 + BitVec.ofNat 64 (16 * k)) ⟨by omega_using [], by omega_using [hk]⟩ (by rw [h12.gpr, o11.gpr, p10])
    (by rw [h12.wr, o11.wr, w10]; exact hw) fun s13 h13 => ?_
  refine wp_vop rfl fun s14 h14 => WP.block_nil ⟨s12.v .v4, x4, ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · rw [h14.mem, h13.mem, h12.mem, o11.mem, m10]
  · rw [h14.v, vbyte_map2 _ _ _ he, h13.v]; exact x4 15 (by decide)
  · rw [h14.get .v2, h13.v, h12.get .v2, o11.v .v2 (by decide), h10.get .v2, c2 e he]
  · rw [h14.other _ (ne (by decide)).symm, h13.v, h12.other _ (ne (by decide)).symm, o11.v _ (nK0 k hk), h10.other _ (ne (by decide)).symm,
      h9.other _ (ne (by decide)).symm, cK e he]
  · have hr' := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [h14.other r hr'.2.2.2.2.1, h13.v, h12.other r hr'.2.2.2.2.1,
      o11.v r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr'.1, hr'.2.1⟩), o8 hr]
  · rw [h14.gpr, h13.gpr, h12.gpr, o11.gpr, p10]
  · rw [h14.rd, h13.rd, h12.rd, o11.rd, d10]
  · rw [h14.wr, h13.wr, h12.wr, o11.wr, w10]
  · rw [h14.sp, h13.sp, h12.sp, o11.sp, q10]

/-! ### The mask of 64 coefficients -/

theorem pairs_ok {a b : VReg} (h0 : a ≠ .v0 ∧ a ≠ .v1 ∧ b ≠ .v0) {F : Nat → BitVec 8} {s : State} (ha : ∀ e < 16, vbyte (s.v a) e = F e)
    (hb : ∀ e < 16, vbyte (s.v b) e = F (16 + e)) :
    WP isa (.block (pairs a b)) s fun s' => (∀ e < 16, vbyte (s'.v a) e = F (2 * e) + F (2 * e + 1)) ∧ VChg [.v0, .v1, a] s s' := by
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => WP.block_nil ⟨fun e he => ?_, ((h1.chg.trans h2.chg).trans h3.chg)⟩
  rw [h3.v, vbyte_map2 _ _ _ he, h2.get .v0, h1.v, h2.v, h1.other a h0.1, h1.other b h0.2.2, (vbyte_uzp _ _ he).1, (vbyte_uzp _ _ he).2]
  by_cases h : e < 8
  · rw [ite_eq_left h, ite_eq_left h, ha _ (by omega_using [h]), ha _ (by omega_using [h])]
  · rw [ite_eq_right h, ite_eq_right h, hb _ (by omega_using [he]), hb _ (by omega_using [he]), show 16 + (2 * e - 16) = 2 * e by omega_using [h],
      show 16 + (2 * e + 1 - 16) = 2 * e + 1 by omega_using [h]]

theorem and_ok {v m : BitVec 128} {b : Nat → Bool} (hv : ∀ e < 16, vbyte v e = if b e then 255 else 0) (hm : ∀ e < 16, vbyte m e = BitVec.ofNat 8 (2 ^ (e % 8)))
    {e : Nat} (he : e < 16) : vbyte (v &&& m) e = bitB (b e) (e % 8) := by
  rw [show vbyte (v &&& m) e = vbyte v e &&& vbyte m e by simp only [vbyte, BitVec.extractLsb'_and], hv e he, hm e he, bitB]
  cases b e
  · exact BitVec.zero_and
  · exact BitVec.allOnes_and

/-- Bit `i` of `x6` is `b i`. -/
theorem gather_ok {b : Nat → Bool} {s : State} (hm : ∀ e < 16, vbyte (s.v .v6) e = BitVec.ofNat 8 (2 ^ (e % 8)))
    (hv : ∀ k < 4, ∀ e < 16, vbyte (s.v (rK k)) e = if b (16 * k + e) then 255 else 0) :
    WP isa (.block gather) s fun s' => (∀ i < 64, (s'.gpr .x6).getLsbD i = b i) ∧ Gv [.x6] [.v0, .v1, .v16, .v17, .v18, .v19] s s' := by
  let F : Nat → BitVec 8 := fun i => bitB (b i) (i % 8)
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => ?_
  have a (k : Nat) (hk : k < 4) (e : Nat) (he : e < 16) : vbyte (s.v (rK k) &&& s.v .v6) e = F (16 * k + e) := by
    rw [and_ok (hv k hk) hm he]; exact congrArg (bitB _) (by omega_using [])
  have v1 : s1.v .v16 = s.v .v16 &&& s.v .v6 := h1.v
  have v2 : s2.v .v17 = s1.v .v17 &&& s1.v .v6 := h2.v
  have v3 : s3.v .v18 = s2.v .v18 &&& s2.v .v6 := h3.v
  have v4 : s4.v .v19 = s3.v .v19 &&& s3.v .v6 := h4.v
  have r0 : ∀ e < 16, vbyte (s4.v .v16) e = F e := fun e he => by
    rw [h4.get .v16, h3.get .v16, h2.get .v16, v1]; exact (a 0 (by decide) e he).trans (congrArg F (Nat.zero_add _))
  have r1 : ∀ e < 16, vbyte (s4.v .v17) e = F (16 + e) := fun e he => by
    rw [h4.get .v17, h3.get .v17, v2, h1.get .v17, h1.get .v6]; exact a 1 (by decide) e he
  have r2 : ∀ e < 16, vbyte (s4.v .v18) e = F (32 + e) := fun e he => by
    rw [h4.get .v18, v3, h2.get .v18, h1.get .v18, h2.get .v6, h1.get .v6]; exact a 2 (by decide) e he
  have r3 : ∀ e < 16, vbyte (s4.v .v19) e = F (32 + (16 + e)) := fun e he => by
    rw [v4, h3.get .v19, h2.get .v19, h1.get .v19, h3.get .v6, h2.get .v6, h1.get .v6, ← Nat.add_assoc]
    exact a 3 (by decide) e he
  show WP isa (.block (pairs .v16 .v17 ++ (pairs .v18 .v19 ++ (pairs .v16 .v18 ++ (pairs .v16 .v16 ++ ([.umov .x .x6 .v16 0] : List Instr)))))) s4 _
  rw [WP.block_append_iff]
  refine WP.mono (pairs_ok (by decide) r0 r1) fun s5 ⟨p5, o5⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pairs_ok (by decide) (F := fun i => F (32 + i)) (fun e he => by rw [o5.v .v18 (by decide)]; exact r2 e he)
    (fun e he => by rw [o5.v .v19 (by decide)]; exact r3 e he)) fun s6 ⟨p6, o6⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pairs_ok (by decide) (F := fun i => F (2 * i) + F (2 * i + 1)) (fun e he => by rw [o6.v .v16 (by decide)]; exact p5 e he)
    (fun e he => by rw [p6 e he, show 2 * (16 + e) = 32 + 2 * e by omega_using [], show 32 + 2 * e + 1 = 32 + (2 * e + 1) by omega_using []])) fun s7 ⟨p7, o7⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pairs_ok (by decide) (F := fun i => vbyte (s7.v .v16) (i % 16)) (fun e he => by rw [Nat.mod_eq_of_lt he])
    (fun e he => by rw [Nat.add_mod_left, Nat.mod_eq_of_lt he])) fun s8 ⟨p8, o8⟩ => ?_
  refine WP.cons (s' := s8.write .x .x6 ((s8.v .v16).extractLsb' 0 64)) rfl (WP.block_nil ⟨fun i hi => ?_, ?_⟩)
  · obtain ⟨j, t, hj, ht, rfl⟩ : ∃ j t, j < 8 ∧ t < 8 ∧ i = 8 * j + t := ⟨i / 8, i % 8, by omega_using [hi], by omega_using [], by omega_using []⟩
    have hF (t : Nat) (ht : t < 8) : F (8 * j + t) = bitB (b (8 * j + t)) t := congrArg (bitB _) (by omega_using [ht])
    have e1 : (s8.v .v16).getLsbD (8 * j + t) = (vbyte (s8.v .v16) j).getLsbD t := by
      rw [vbyte, BitVec.getLsbD_extractLsb', decide_eq_true ht, Bool.true_and]
    rw [MlKem.AArch64.write_x_gpr, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add, e1, p8 _ (by omega_using [hj])]
    rw [show 2 * j % 16 = 2 * j by omega_using [hj], show (2 * j + 1) % 16 = 2 * j + 1 by omega_using [hj], p7 _ (by omega_using [hj]), p7 _ (by omega_using [hj]),
      show 2 * (2 * (2 * j)) = 8 * j + 0 by omega_using [], show 2 * (2 * (2 * j) + 1) = 8 * j + 2 by omega_using [],
      show 2 * (2 * (2 * j + 1)) = 8 * j + 4 by omega_using [], show 2 * (2 * (2 * j + 1) + 1) = 8 * j + 6 by omega_using [],
      show 8 * j + 0 + 1 = 8 * j + 1 from rfl, show 8 * j + 2 + 1 = 8 * j + 3 from rfl, show 8 * j + 4 + 1 = 8 * j + 5 from rfl, show 8 * j + 6 + 1 = 8 * j + 7 from rfl,
      hF 0 (by decide), hF 1 (by decide), hF 2 (by decide), hF 3 (by decide), hF 4 (by decide), hF 5 (by decide), hF 6 (by decide), hF 7 (by decide),
      bits8 _ _ _ _ _ _ _ _ _ ht]
    exact getD8 (fun t => b (8 * j + t)) ht
  · exact (((((((chgGv h1.chg).trans (chgGv h2.chg)).trans ((chgGv h3.chg).trans (chgGv h4.chg))).trans (chgGv o5)).trans (chgGv o6)).trans (chgGv o7)).trans
      (chgGv o8)).trans (Gp.write s8 .x6 _).gv |>.mono

/-! ### The offsets -/

/-- `vg_mldsa_windows(c = x0, w = x1, b = x2, base = x3, d = x4)`. -/
def wdK : Contract isa where
  pre s := s.rd = [pR (s.gpr .x0)] ∧ s.wr = [⟨s.gpr .x1, 244⟩, ⟨s.gpr .x2, 512⟩] ∧ (⟨s.gpr .x1, 244⟩ : Region).Disjoint (pR (s.gpr .x0)) ∧
    (⟨s.gpr .x2, 512⟩ : Region).Disjoint (pR (s.gpr .x0)) ∧ (⟨s.gpr .x1, 244⟩ : Region).Disjoint ⟨s.gpr .x2, 512⟩ ∧
    ChalAt s.mem (s.gpr .x0) ∧ (s.gpr .x3).toNat ≤ 4096 ∧ 60 * (s.gpr .x4).toNat ≤ (s.gpr .x3).toNat
  post s s' := (∀ k < (winOffs (fun i => (coeffAt s.mem (s.gpr .x0) i).toNat) 256).length,
      (coeffAt s'.mem (s.gpr .x1) k).toNat = (winOffs (fun i => (coeffAt s.mem (s.gpr .x0) i).toNat) 256).getD k 0) ∧
    (coeffAt s'.mem (s.gpr .x1) (winOffs (fun i => (coeffAt s.mem (s.gpr .x0) i).toNat) 256).length).toNat = 768 ∧
    ∀ j < 256, (halfAt s'.mem (s.gpr .x2) j).toNat = (s.gpr .x3).toNat - (s.gpr .x4).toNat * flips (fun i => (coeffAt s.mem (s.gpr .x0) i).toNat) j 256
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧
    s₁.sp = s₂.sp ∧ Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .x0) 1024) = Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .x0) 1024)

namespace Wd
variable (σ : State)
abbrev cA : Addr := σ.gpr .x0
abbrev wA : Addr := σ.gpr .x1
abbrev bA : Addr := σ.gpr .x2
/-- Coefficient `i` of the challenge. -/
abbrev co (i : Nat) : BitVec 32 := coeffAt σ.mem (cA σ) i
@[inherit_doc co] abbrev cn (i : Nat) : Nat := (co σ i).toNat
/-- The offsets of the first `i` coefficients. -/
abbrev ofs (i : Nat) : List Nat := winOffs (cn σ) i
/-- Whether coefficient `i` is not 0. -/
abbrev nz (i : Nat) : Bool := decide (co σ i ≠ 0)
/-- The sum of the first `n` coefficients. -/
abbrev Sg (n : Nat) : BitVec 8 := sumB (fun i => sg (cn σ i)) n

/-- What the code leaves alone. -/
structure Fx (s : State) : Prop where
  fr : Frame [⟨wA σ, 244⟩, ⟨bA σ, 512⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  x2 : s.gpr .x2 = σ.gpr .x2
  x3 : s.gpr .x3 = σ.gpr .x3
  x4 : s.gpr .x4 = σ.gpr .x4

/-- The offsets of the first `n` coefficients are written. -/
structure Wo (n : Nat) (s : State) : Prop where
  x1 : s.gpr .x1 = coeffAddr (wA σ) (ofs σ n).length
  out : ∀ k < (ofs σ n).length, (coeffAt s.mem (wA σ) k).toNat = (ofs σ n).getD k 0

/-- In group `g` of 64 coefficients. -/
structure Cs (g : Nat) (s : State) : Prop where
  x0 : s.gpr .x0 = coeffAddr (cA σ) (64 * g)
  x5 : s.gpr .x5 = bA σ + BitVec.ofNat 64 (256 + 64 * g)
  x8 : s.gpr .x8 = BitVec.ofNat 64 (256 - 64 * g)
  x10 : s.gpr .x10 = 256
  v6 : ∀ e < 16, vbyte (s.v .v6) e = BitVec.ofNat 8 (2 ^ (e % 8))
  v7 : s.v .v7 = 0

/-- The sums up to each of the first `16 h` coefficients are written. -/
structure Pf (h : Nat) (s : State) : Prop where
  out : ∀ j < 16 * h, s.mem (bA σ + BitVec.ofNat 64 (256 + j)) = Sg σ (j + 1)
  v2 : ∀ e < 16, vbyte (s.v .v2) e = sumB (fun k => ng (cn σ (16 * k + e))) h
  v4 : ∀ e < 16, vbyte (s.v .v4) e = Sg σ (16 * h)

/-- Before group `g`. -/
structure Gr (g : Nat) (s : State) : Prop where
  fx : Fx σ s
  wo : Wo σ (64 * g) s
  cs : Cs σ g s
  pf : Pf σ (4 * g) s

/-- After `k` times 16 coefficients of group `g`. -/
structure Mk (g k : Nat) (s : State) : Prop where
  fx : Fx σ s
  wo : Wo σ (64 * g) s
  cs : Cs σ g s
  pf : Pf σ (4 * g + k) s
  msk : ∀ l < k, ∀ e < 16, vbyte (s.v (rK l)) e = if nz σ (64 * g + (16 * l + e)) then 255 else 0

/-- Before bit `p` of the mask of group `g`. -/
structure Bl (g p : Nat) (s : State) : Prop where
  fx : Fx σ s
  wo : Wo σ (64 * g + p) s
  cs : Cs σ g s
  pf : Pf σ (4 * (g + 1)) s
  x6 : ∀ i < 64, (s.gpr .x6).getLsbD i = (decide (p ≤ i) && nz σ (64 * g + i))

/-- After the windows of group `g`. -/
structure Dn (g : Nat) (s : State) : Prop where
  fx : Fx σ s
  wo : Wo σ (64 * (g + 1)) s
  cs : Cs σ g s
  pf : Pf σ (4 * (g + 1)) s

variable {σ}

theorem gvFx {rs : List Reg} {vs : List VReg} {s s' : State} (g : Gv rs vs s s') (h : Fx σ s) (hr : ∀ r ∈ [Reg.x2, .x3, .x4], r ∉ rs := by decide) : Fx σ s' :=
  ⟨by rw [g.mem]; exact h.fr, g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp, by rw [g.gpr _ (hr _ (by decide)), h.x2], by rw [g.gpr _ (hr _ (by decide)), h.x3],
    by rw [g.gpr _ (hr _ (by decide)), h.x4]⟩

theorem Wo.same {n : Nat} {s s' : State} (h : Wo σ n s) (e : s'.gpr .x1 = s.gpr .x1) (m : s'.mem = s.mem) : Wo σ n s' :=
  ⟨e.trans h.x1, by rw [m]; exact h.out⟩

theorem Wo.skip {n : Nat} {s : State} (h : Wo σ n s) (k : Nat) (hz : ∀ i, n ≤ i → i < n + k → nz σ i = false) : Wo σ (n + k) s := by
  have e : ofs σ (n + k) = ofs σ n := ofs_skip _ _ _ fun i h1 h2 => by
    have := of_decide_eq_false (hz i h1 h2)
    show (co σ i).toNat = 0
    rw [Classical.not_not.mp this]; rfl
  exact ⟨by rw [e]; exact h.x1, by rw [e]; exact h.out⟩

theorem Pf.same {n : Nat} {s s' : State} (h : Pf σ n s) (m : s'.mem = s.mem) (v2 : s'.v .v2 = s.v .v2) (v4 : s'.v .v4 = s.v .v4) : Pf σ n s' :=
  ⟨by rw [m]; exact h.out, by rw [v2]; exact h.v2, by rw [v4]; exact h.v4⟩

theorem gvCs {g : Nat} {rs : List Reg} {vs : List VReg} {s s' : State} (k : Gv rs vs s s') (h : Cs σ g s) (hr : ∀ r ∈ [Reg.x0, .x5, .x8, .x10], r ∉ rs := by decide)
    (hv : ∀ r ∈ [VReg.v6, .v7], r ∉ vs := by decide) : Cs σ g s' :=
  ⟨by rw [k.gpr _ (hr _ (by decide)), h.x0], by rw [k.gpr _ (hr _ (by decide)), h.x5], by rw [k.gpr _ (hr _ (by decide)), h.x8], by rw [k.gpr _ (hr _ (by decide)), h.x10],
    by rw [k.v _ (hv _ (by decide))]; exact h.v6, by rw [k.v _ (hv _ (by decide)), h.v7]⟩

variable (hp : wdK.pre σ)
include hp

theorem ofs_len {n : Nat} (hn : n ≤ 256) : (ofs σ n).length ≤ 60 := by
  have := ofs_mono (cn σ) n (256 - n)
  rw [Nat.add_sub_cancel' hn] at this
  exact Nat.le_trans this hp.2.2.2.2.2.1.len

theorem co_in {s : State} (h : Fx σ s) {i k : Nat} (hi : i + k ≤ 256) : InRegions (s.rd ++ s.wr) (coeffAddr (cA σ) i) (4 * k) :=
  ⟨pR (cA σ), by rw [h.rd, hp.1]; simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩

theorem c_dis : ∀ r ∈ [(⟨wA σ, 244⟩ : Region), ⟨bA σ, 512⟩], (pR (cA σ)).Disjoint r := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hp.2.2.1.symm
  · exact hp.2.2.2.1.symm

theorem co_get {s : State} (h : Fx σ s) {i : Nat} (hi : i < 256) : s.mem.readW (coeffAddr (cA σ) i) 32 = co σ i :=
  h.fr.readW (coeff_contains _ (by rw [n_eq]; exact hi)) (c_dis hp) (by decide)

/-- A write to the halfwords leaves the offsets alone. -/
theorem Wo.frame {n : Nat} (hn : n ≤ 256) {s s' : State} (h : Wo σ n s) (e : s'.gpr .x1 = s.gpr .x1) (f : Frame [⟨bA σ, 512⟩] s.mem s'.mem) : Wo σ n s' := by
  have hL := ofs_len hp hn
  refine ⟨e.trans h.x1, fun k hk => ?_⟩
  rw [← h.out k hk, coeffAt_eq, coeffAt_eq]
  refine congrArg _ (f.readW (r := ⟨wA σ, 244⟩) (Offset.contains_base _ (by omega_using [hk, hL]) (by omega_using [hk, hL]))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.1) (by decide))

/-- A write to the offsets leaves the sums alone. -/
theorem Pf.frame {n : Nat} (hn : n ≤ 16) {s s' : State} (h : Pf σ n s) (f : Frame [⟨wA σ, 244⟩] s.mem s'.mem) (v : s'.v = s.v) : Pf σ n s' := by
  refine ⟨fun j hj => ?_, by rw [v]; exact h.v2, by rw [v]; exact h.v4⟩
  rw [← h.out j hj]
  exact f.bytes (R := ⟨bA σ, 512⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.1.symm) (show 512 ≤ 2 ^ 64 by decide)
    (by show _ < 512; omega_using [hj, hn])

/-- Coefficient `n`, which is not 0. -/
theorem Wo.next {n : Nat} (hn : n < 256) {s s' : State} (h : Wo σ n s) (hz : nz σ n = true) {v : BitVec 32}
    (hv : v.toNat = 256 - n + if cn σ n = 1 then 0 else 256) (hs : s'.gpr .x1 = s.gpr .x1 + BitVec.ofNat 64 4)
    (hm : s'.mem = s.mem.writeW (s.gpr .x1) v) : Wo σ (n + 1) s' ∧ Frame [⟨wA σ, 244⟩] s.mem s'.mem := by
  have hL := ofs_len hp (Nat.le_of_lt hn)
  have hc0 : cn σ n ≠ 0 := fun e => of_decide_eq_true hz (BitVec.eq_of_toNat_eq e)
  have hL' : ofs σ (n + 1) = ofs σ n ++ [256 - n + if cn σ n = 1 then 0 else 256] := by rw [ofs, winOffs, ifn hc0]
  have hl : (ofs σ (n + 1)).length = (ofs σ n).length + 1 := by rw [hL', List.length_append]; rfl
  rw [h.x1] at hm hs
  refine ⟨⟨by rw [hs, hl]; exact coeffAddr_add _ _ 1, fun j hj => ?_⟩, ?_⟩
  · rw [hm]
    by_cases e : j = (ofs σ n).length
    · subst e
      rw [coeffAt_writeW_self, hL', List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hv]; rfl
    · have hj' : j < (ofs σ n).length := by rw [hl] at hj; omega_using [hj, e]
      rw [coeffAt_writeW_ne _ _ (by rw [n_eq]; omega_using [hj', hL]) (by rw [n_eq]; omega_using [hL]) e, h.out j hj', hL',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
  · rw [hm]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL]))

omit hp in
/-- `offBody`, with `x` the coefficient. -/
theorem offBody_ok {s : State} {z : BitVec 64} {x : BitVec 32} (hz : (s.gpr .x6).reverse.clz = z) (hx : s.mem.readW (s.gpr .x0 + z <<< 2) 32 = x) (h10 : s.gpr .x10 = 256)
    (r1 : InRegions (s.rd ++ s.wr) (s.gpr .x0 + z <<< 2) 4) (r2 : InRegions s.wr (s.gpr .x1) 4) :
    WP isa (.block offBody) s fun s' => (∀ r, r ∉ [Reg.x7, .x9, .x6, .x1] → s'.gpr r = s.gpr r) ∧ s'.v = s.v ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.gpr .x1 = s.gpr .x1 + BitVec.ofNat 64 4 ∧
      s'.mem = s.mem.writeW (s.gpr .x1) ((s.gpr .x8 - z + (x.setWidth 64 >>> 14 &&& 256)).setWidth 32) ∧
      s'.gpr .x6 = s.gpr .x6 &&& (s.gpr .x6 - BitVec.ofNat 64 1) := by
  subst hx
  unfold offBody
  arun [reduceExec, addrR, State.load, State.store, MemSize.log, MemSize.bytes, hz, r1, r2, h10, Option.bind_some, Option.map_some]
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]
  · and_intros <;> rfl

/-! ### The mask of a group -/

omit hp in
theorem x5_eq (g k : Nat) (a : Addr) : a + BitVec.ofNat 64 (256 + 64 * g) + BitVec.ofNat 64 (16 * k) = a + BitVec.ofNat 64 (256 + 16 * (4 * g + k)) := by
  rw [Offset.add_add]
  exact congrArg (a + BitVec.ofNat 64 ·) (by omega_using [])

omit hp in
/-- 16 bytes of sums. -/
theorem Pf.next {h : Nat} (hh : h < 16) {s s' : State} (p : Pf σ h s) {x : BitVec 128} (hx : ∀ e < 16, vbyte x e = Sg σ (16 * h + (e + 1)))
    (hm : s'.mem = s.mem.write (bA σ + BitVec.ofNat 64 (256 + 16 * h)) 16 x) (h4 : ∀ e < 16, vbyte (s'.v .v4) e = Sg σ (16 * (h + 1)))
    (h2 : ∀ e < 16, vbyte (s'.v .v2) e = sumB (fun k => ng (cn σ (16 * k + e))) (h + 1)) : Pf σ (h + 1) s' := by
  refine ⟨fun j hj => ?_, h2, h4⟩
  rw [hm]
  by_cases c : j < 16 * h
  · rw [← p.out j c]
    refine Mem.write_apply ?_
    rw [Offset.lt_iff _ _ (by omega_using [hh]), Mem.sub_ofNat_toNat _ (by omega_using [hj, hh])]
    omega_using [c]
  · obtain ⟨e, rfl⟩ : ∃ e, j = 16 * h + e := ⟨j - 16 * h, by omega_using [c]⟩
    have he : e < 16 := by omega_using [hj]
    rw [← Nat.add_assoc, ← Offset.add_add (bA σ) (256 + 16 * h) e, ← vbyte_read (s.mem.write (bA σ + BitVec.ofNat 64 (256 + 16 * h)) 16 x) _ he, Nat.add_assoc, ← hx e he]
    exact congrArg (vbyte · e) (Mem.readW_writeW_self s.mem _ 16 x (by decide))

theorem masks1_ok {g k : Nat} (hg : g < 4) (hk : k < 4) {s : State} (h : Mk σ g k s) : WP isa (.block (masks k)) s (Mk σ g (k + 1)) := by
  have hi : 4 * g + k < 16 := by omega_using [hg, hk]
  have h67 : ∀ k < 4, VReg.v6 ∉ mkV k ∧ VReg.v7 ∉ mkV k := by decide
  have hlk : ∀ k < 4, ∀ l < k, rK l ∉ mkV k := by decide
  have ha (l : Nat) : s.gpr .x0 + BitVec.ofNat 64 (64 * k + 16 * l) = coeffAddr (cA σ) (16 * (4 * g + k) + 4 * l) := by
    rw [h.cs.x0, show 64 * k + 16 * l = 4 * (16 * k + 4 * l) by omega_using [], coeffAddr_add]
    exact congrArg (coeffAddr _) (by omega_using [])
  refine WP.mono (masks_ok hk (c := fun e => co σ (16 * (4 * g + k) + e)) (fun e he => hp.2.2.2.2.2.1.co _ (by omega_using [hi, he])) h.cs.v7 h.pf.v4 h.pf.v2
    (fun l hl => ?_) ⟨⟨bA σ, 512⟩, by rw [h.fx.wr, hp.2.1]; simp, by rw [h.cs.x5, x5_eq]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩)
    fun s' ⟨x, hx, hm, h4, h2, hr, hv, hgp, hrd, hwr, hsp⟩ => ?_
  · rw [ha]
    refine ⟨co_in hp h.fx (k := 4) (by omega_using [hi, hl]), fun e he => ?_⟩
    rw [VG.Proof.MlDsa.AArch64.Arith.Neon.vword_read16 _ _ he, coeffAddr_add, co_get hp h.fx (by omega_using [hi, hl, he]), Nat.add_assoc]
  · rw [h.cs.x5, x5_eq] at hm
    have hf : Frame [⟨bA σ, 512⟩] s.mem s'.mem := by
      rw [hm]; exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
    refine ⟨⟨h.fx.fr.trans (hf.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp), hrd.trans h.fx.rd, hwr.trans h.fx.wr, hsp.trans h.fx.sp, by rw [hgp, h.fx.x2],
      by rw [hgp, h.fx.x3], by rw [hgp, h.fx.x4]⟩, h.wo.frame hp (by omega_using [hg]) (by rw [hgp]) hf,
      ⟨by rw [hgp, h.cs.x0], by rw [hgp, h.cs.x5], by rw [hgp, h.cs.x8], by rw [hgp, h.cs.x10], by rw [hv _ (h67 k hk).1]; exact h.cs.v6,
        by rw [hv _ (h67 k hk).2, h.cs.v7]⟩, h.pf.next hi (fun e he => ?_) hm (fun e he => ?_) (fun e he => ?_), fun l hl e he => ?_⟩
    · exact (hx e he).trans (sumB_add _ _ _).symm
    · rw [h4 e he, Sg, Sg, Nat.mul_succ, sumB_add]
    · rw [h2 e he]; rfl
    · by_cases c : l = k
      · subst c
        rw [hr e he, show 64 * g + (16 * l + e) = 16 * (4 * g + l) + e by omega_using []]
        simp only [nz, decide_eq_true_eq]
      · rw [hv _ (hlk k hk l (by omega_using [hl, c])), h.msk l (by omega_using [hl, c]) e he]

theorem masks_all {g : Nat} (hg : g < 4) {s : State} (h : Mk σ g 0 s) : ∀ k ≤ 4, WP isa (.block ((List.range k).flatMap masks)) s (Mk σ g k)
  | 0, _ => WP.block_nil h
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (masks_all hg h k (Nat.le_of_succ_le hk)) fun u hu => ?_
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact masks1_ok hp hg hk hu

theorem bits_ok {g : Nat} (hg : g < 4) {s : State} (h : Gr σ g s) : WP isa (.block ((List.range 4).flatMap masks ++ gather)) s (Bl σ g 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (masks_all hp hg ⟨h.fx, h.wo, h.cs, h.pf, fun _ h => absurd h (Nat.not_lt_zero _)⟩ 4 (Nat.le_refl 4)) fun u hu => ?_
  refine WP.mono (gather_ok (b := fun i => nz σ (64 * g + i)) hu.cs.v6 hu.msk) fun w ⟨h6, k⟩ => ?_
  exact ⟨gvFx k hu.fx, hu.wo.same (k.gpr _ (by decide)) k.mem, gvCs k hu.cs, hu.pf.same k.mem (k.v _ (by decide)) (k.v _ (by decide)), fun i hi => by
    rw [h6 i hi, decide_eq_true (Nat.zero_le i), Bool.true_and]⟩

/-! ### The windows of a group -/

omit hp in
/-- The next bit. -/
theorem Bl.ctz {g p : Nat} {s : State} (h : Bl σ g p s) (h0 : s.gpr .x6 ≠ 0) : (s.gpr .x6).ctz.toNat < 64 ∧ p ≤ (s.gpr .x6).ctz.toNat ∧
    nz σ (64 * g + (s.gpr .x6).ctz.toNat) = true ∧ ∀ i, p ≤ i → i < (s.gpr .x6).ctz.toNat → nz σ (64 * g + i) = false := by
  have h1 := BitVec.getLsbD_true_ctz_of_ne_zero h0
  have hl : (s.gpr .x6).ctz.toNat < 64 := BitVec.lt_of_getLsbD h1
  rw [h.x6 _ hl, Bool.and_eq_true, decide_eq_true_eq] at h1
  refine ⟨hl, h1.1, h1.2, fun i h2 h3 => ?_⟩
  have := BitVec.getLsbD_false_of_lt_ctz h3
  rwa [h.x6 _ (Nat.lt_trans h3 hl), decide_eq_true h2, Bool.true_and] at this

theorem off_ok {g p : Nat} (hg : g < 4) {s : State} (h : Bl σ g p s) (h0 : s.gpr .x6 ≠ 0) :
    WP isa (.block offBody) s (Bl σ g ((s.gpr .x6).ctz.toNat + 1)) := by
  obtain ⟨hl, h1, h2, h3⟩ := h.ctz h0
  have hw : Wo σ (64 * g + (s.gpr .x6).ctz.toNat) s := by
    have := h.wo.skip ((s.gpr .x6).ctz.toNat - p) fun i a b => by
      have := h3 (i - 64 * g) (by omega_using [a]) (by omega_using [a, b, h1])
      rwa [Nat.add_sub_cancel' (by omega_using [a])] at this
    rwa [Nat.add_assoc, Nat.add_sub_cancel' h1] at this
  have e4 : (s.gpr .x6).ctz <<< 2 = BitVec.ofNat 64 (4 * (s.gpr .x6).ctz.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
  have hc0 : ∀ {i}, i < 64 → _ := fun {i} hi => clear_low (i := i) h0 hi
  have hr := h.x6
  have ha : s.gpr .x0 + (s.gpr .x6).ctz <<< 2 = coeffAddr (cA σ) (64 * g + (s.gpr .x6).ctz.toNat) := by
    rw [h.cs.x0, e4]; exact coeffAddr_add _ _ _
  have hL := ofs_len hp (n := 64 * g + (s.gpr .x6).ctz.toNat) (by omega_using [hg, hl])
  have hv := (off_val (hp.2.2.2.2.2.1.co (64 * g + (s.gpr .x6).ctz.toNat) (by omega_using [hg, hl])) (i := 64 * g + (s.gpr .x6).ctz.toNat) (by omega_using [hg, hl])).1
  refine WP.mono (offBody_ok (BitVec.ctz_eq_reverse_clz ..).symm rfl h.cs.x10 (by rw [ha]; exact co_in hp h.fx (k := 1) (by omega_using [hg, hl]))
    ⟨⟨wA σ, 244⟩, by rw [h.fx.wr, hp.2.1]; simp, by rw [hw.x1]; exact Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL])⟩)
    fun s' ⟨k, kv, krd, kwr, ksp, h1', hm, h6⟩ => ?_
  have hN := hw.next hp (by omega_using [hg, hl]) h2 ?_ h1' hm
  · refine ⟨⟨h.fx.fr.trans (hN.2.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp), krd.trans h.fx.rd, kwr.trans h.fx.wr, ksp.trans h.fx.sp, by rw [k _ (by decide), h.fx.x2],
      by rw [k _ (by decide), h.fx.x3], by rw [k _ (by decide), h.fx.x4]⟩, hN.1,
      ⟨by rw [k _ (by decide), h.cs.x0], by rw [k _ (by decide), h.cs.x5], by rw [k _ (by decide), h.cs.x8], by rw [k _ (by decide), h.cs.x10], by rw [kv]; exact h.cs.v6,
        by rw [kv, h.cs.v7]⟩, h.pf.frame hp (by omega_using [hg]) hN.2 kv, fun i hi => ?_⟩
    rw [h6, show s.gpr .x6 - BitVec.ofNat 64 1 = s.gpr .x6 + BitVec.ofInt 64 (-1) from BitVec.sub_eq_add_neg _ _, hc0 hi, hr i hi]
    by_cases c : p ≤ i
    · rw [decide_eq_true c, Bool.true_and]
      rcases Nat.lt_trichotomy i (s.gpr .x6).ctz.toNat with d | d | d
      · rw [h3 i c d, Bool.false_and, Bool.and_false]
      · rw [decide_eq_false (fun e => e d), decide_eq_false (show ¬ (s.gpr .x6).ctz.toNat + 1 ≤ i by omega_using [d]), Bool.and_false, Bool.false_and]
      · rw [decide_eq_true (Nat.ne_of_gt d), decide_eq_true (show (s.gpr .x6).ctz.toNat + 1 ≤ i from d), Bool.and_true, Bool.true_and]
    · rw [decide_eq_false c, decide_eq_false (show ¬ (s.gpr .x6).ctz.toNat + 1 ≤ i by omega_using [c, h1]), Bool.false_and, Bool.false_and]
  · rw [ha, co_get hp h.fx (by omega_using [hg, hl]), h.cs.x8]
    have hne : cn σ (64 * g + (s.gpr .x6).ctz.toNat) ≠ 0 := fun e => of_decide_eq_true h2 (BitVec.eq_of_toNat_eq e)
    have e : BitVec.ofNat 64 (256 - 64 * g) - (s.gpr .x6).ctz = BitVec.ofNat 64 (256 - (64 * g + (s.gpr .x6).ctz.toNat)) := by
      have t : (s.gpr .x6).ctz = BitVec.ofNat 64 (s.gpr .x6).ctz.toNat :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
      refine (congrArg (BitVec.ofNat 64 (256 - 64 * g) - ·) t).trans ?_
      rw [Offset.ofNat_sub_ofNat (by omega_using [hg, hl]), Nat.sub_sub]
    rw [e, BitVec.add_comm, BitVec.toNat_setWidth, hv, Nat.mod_eq_of_lt (by split <;> omega_using [])]
    exact congrArg (256 - (64 * g + (s.gpr .x6).ctz.toNat) + ·) (ite_congr (propext ⟨fun h => h.resolve_right hne, .inl⟩) (fun _ => rfl) fun _ => rfl)

omit hp in
/-- With no bit left. -/
theorem Bl.done {g p : Nat} {s : State} (h : Bl σ g p s) (hp : p ≤ 64) (h0 : s.gpr .x6 = 0) : Dn σ g s := by
  have := h.wo.skip (64 - p) fun i a b => by
    have hr := h.x6 (i - 64 * g) (by omega_using [a, b, hp])
    rwa [h0, show (0 : BitVec 64).getLsbD (i - 64 * g) = false from BitVec.getLsbD_zero, decide_eq_true (by omega_using [a]), Bool.true_and,
      Nat.add_sub_cancel' (by omega_using [a]), eq_comm] at hr
  rw [Nat.add_assoc, Nat.add_sub_cancel' hp] at this
  exact ⟨h.fx, this, h.cs, h.pf⟩

theorem offs1_ok {g : Nat} (hg : g < 4) {s : State} (h : Bl σ g 0 s) (h0 : s.gpr .x6 ≠ 0) :
    WP isa (.loop (.block offBody) (.nonzero .x .x6)) s (Dn σ g) := by
  refine WP.loop (M := isa) (fun n s => ∃ p ≤ 64, n = 64 - p ∧ Bl σ g p s ∧ s.gpr .x6 ≠ 0) ?_ 64 s ⟨0, by decide, rfl, h, h0⟩
  rintro n s ⟨p, hp', rfl, h, h0⟩
  obtain ⟨hl, h1, _⟩ := h.ctz h0
  refine WP.mono (off_ok hp hg h h0) fun s' h' => ?_
  have e := MlKem.AArch64.eval_nonzero s' .x6
  by_cases c : s'.gpr .x6 = 0
  · exact .inl ⟨e.trans (by rw [c]; rfl), h'.done hl c⟩
  · exact .inr ⟨e.trans (congrArg some (bne_iff_ne.mpr c)), 64 - ((s.gpr .x6).ctz.toNat + 1), by omega_using [hl, h1], _, hl, rfl, h', c⟩

theorem ite_ok {g : Nat} (hg : g < 4) {s : State} (h : Bl σ g 0 s) :
    WP isa (.ite (.zero .x .x6) (.block []) (.loop (.block offBody) (.nonzero .x .x6))) s (Dn σ g) :=
  WP.ite (s.gpr .x6 == 0) (by simp [eval, State.read]) (fun c => WP.block_nil (h.done (by decide) (beq_iff_eq.mp c))) fun c => offs1_ok hp hg h (beq_eq_false_iff_ne.mp c)

omit hp in
theorem gend_ok {g : Nat} (hg : g < 4) {s : State} (h : Dn σ g s) :
    WP isa (.block [.addImm .x .x0 .x0 256, .addImm .x .x5 .x5 64, .subImm .x .x8 .x8 64]) s (Gr σ (g + 1)) := by
  refine WP.mono (Q := fun (u : State) => Gp [.x0, .x5, .x8] s u ∧ u.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 256 ∧
      u.gpr .x5 = s.gpr .x5 + BitVec.ofNat 64 64 ∧ u.gpr .x8 = s.gpr .x8 - BitVec.ofNat 64 64) (by arun; gpd) fun u ⟨k, h0, h5, h8⟩ => ?_
  refine ⟨gvFx k.gv h.fx, h.wo.same (k.gpr _ (by decide)) k.mem, ⟨?_, ?_, ?_, by rw [k.gpr _ (by decide), h.cs.x10], by rw [k.v]; exact h.cs.v6, by rw [k.v, h.cs.v7]⟩,
    h.pf.same k.mem (by rw [k.v]) (by rw [k.v])⟩
  · rw [h0, h.cs.x0]; exact coeffAddr_add _ _ 64
  · rw [h5, h.cs.x5, Offset.add_add, Nat.add_assoc, ← Nat.mul_succ]
  · rw [h8, h.cs.x8, Offset.ofNat_sub_ofNat (by omega_using [hg]), Nat.sub_sub]; rfl

theorem group_ok {g : Nat} (hg : g < 4) {s : State} (h : Gr σ g s) : WP isa offs s (Gr σ (g + 1)) :=
  WP.seq (WP.mono (bits_ok hp hg h) fun _ h1 => WP.seq (WP.mono (ite_ok hp hg h1) fun _ h2 => gend_ok hg h2))

theorem groups_ok {s : State} (h : Gr σ 0 s) : WP isa (.loop offs (.nonzero .x .x8)) s (Gr σ 4) := by
  refine WP.loop (M := isa) (fun n s => ∃ g < 4, n = 4 - g ∧ Gr σ g s) ?_ 4 s ⟨0, by decide, rfl, h⟩
  rintro n s ⟨g, hg, rfl, h⟩
  refine WP.mono (group_ok hp hg h) fun s' h' => ?_
  have h8 : ∀ g < 4, g + 1 ≠ 4 → (BitVec.ofNat 64 (256 - 64 * (g + 1)) != 0) = true := by decide
  have e := (MlKem.AArch64.eval_nonzero s' .x8).trans (by rw [h'.cs.x8])
  by_cases c : g + 1 = 4
  · rw [c] at e h'
    exact .inl ⟨e.trans rfl, h'⟩
  · exact .inr ⟨e.trans (congrArg some (h8 g hg c)), 4 - (g + 1), by omega_using [hg], g + 1, by omega_using [hg, c], rfl, h'⟩

end Wd

/-! ### The halfwords -/

namespace Wd

theorem vhalf_dup {x : BitVec 64} {e : Nat} (he : e < 8) : vhalf (VArr.h8.map2 (fun w _ _ => x.setWidth w) 0 0) e = x.setWidth 16 := by
  rw [vhalf_map2 _ _ _ he]

theorem sum_ofNat (f : Nat → Nat) : ∀ n, BitVec.ofNat 8 ((List.range n).map f).sum = sumB (fun e => BitVec.ofNat 8 (f e)) n
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, BitVec.ofNat_add, sum_ofNat f n, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; rfl

theorem addv_b16 (x : BitVec 128) : BitVec.ofNat 8 (VArr.b16.laneSum x) = sumB (fun e => vbyte x e) 16 := by
  rw [VArr.laneSum, VArr.lanes, List.map_map]
  refine (sum_ofNat _ 16).trans (sumB_congr fun e _ => ?_)
  apply BitVec.eq_of_toNat_eq
  show ((vbyte x e).setWidth 128).toNat % 2 ^ 8 = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (vbyte x e).isLt (by decide)), Nat.mod_eq_of_lt (vbyte x e).isLt]

theorem ext_mod (n : Nat) : (BitVec.ofNat 128 (n % 2 ^ 8)).extractLsb' (8 * 0) 8 = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  exact Nat.mod_mod _ _

/-- The sum of the bytes, in every byte. -/
theorem dup_addv {x y : BitVec 128} (hy : y = BitVec.ofNat 128 (VArr.b16.laneSum x % 2 ^ 8)) {e : Nat} (he : e < 16) :
    vbyte (VArr.b16.map2 (fun w _ _ => y.extractLsb' (w * 0) w) 0 0) e = sumB (fun e => vbyte x e) 16 := by
  rw [vbyte_map2 _ _ _ he, hy, ext_mod, addv_b16]

/-- One halfword. -/
theorem half_val {x b d : BitVec 16} {P N : BitVec 8} {f B D : Nat} (hB : B ≤ 4096) (hD : 60 * D ≤ B) (hf : f ≤ 60) (hx : x.toNat = (P - N).toNat) (hP : BitVec.ofNat 8 f = P - N)
    (hb : b = BitVec.ofNat 16 B) (hd : d = BitVec.ofNat 16 D) : (b - x * d).toNat = B - D * f := by
  have hx' : x = BitVec.ofNat 16 f := by
    apply BitVec.eq_of_toNat_eq
    rw [hx, ← hP, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hf]), Nat.mod_eq_of_lt (by omega_using [hf])]
  have hm : f * D ≤ 60 * D := Nat.mul_le_mul_right D hf
  rw [hx', hb, hd, ← BitVec.ofNat_mul, Offset.ofNat_sub_ofNat (Nat.le_trans hm hD), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hB]), Nat.mul_comm f]

variable (σ : State) (m1 : Mem)

/-- Coefficient `j`'s halfword. -/
abbrev hw (j : Nat) : Nat := (σ.gpr .x3).toNat - (σ.gpr .x4).toNat * flips (cn σ) j 256

/-- The first `16 i` halfwords are written, over the bytes of the sums. -/
structure Hw (i : Nat) (s : State) : Prop where
  x2 : s.gpr .x2 = bA σ + BitVec.ofNat 64 (32 * i)
  x5 : s.gpr .x5 = bA σ + BitVec.ofNat 64 (256 + 16 * i)
  v2 : ∀ e < 16, vbyte (s.v .v2) e = sumB (fun i => ng (cn σ i)) 256
  v3 : ∀ e < 8, vhalf (s.v .v3) e = BitVec.ofNat 16 (σ.gpr .x3).toNat
  v5 : ∀ e < 8, vhalf (s.v .v5) e = BitVec.ofNat 16 (σ.gpr .x4).toNat
  v7 : s.v .v7 = 0
  out : ∀ j < 16 * i, (halfAt s.mem (bA σ) j).toNat = hw σ j
  sums : ∀ j < 256, 16 * i ≤ j → s.mem (bA σ + BitVec.ofNat 64 (256 + j)) = Sg σ (j + 1)
  fr : Frame [⟨bA σ, 512⟩] m1 s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp

omit m1 in
theorem sum_ng : sumB (fun e => sumB (fun k => ng (cn σ (16 * k + e))) (4 * 4)) 16 = sumB (fun i => ng (cn σ i)) 256 :=
  sum_lanes (fun i => ng (cn σ i)) 16

variable {σ m1}

theorem wend_ok (s : State) : WP isa (.block [.addImm .x .x2 .x2 32, .addImm .x .x5 .x5 16, .subImm .x .x8 .x8 1]) s fun s' =>
    Gp [.x2, .x5, .x8] s s' ∧ s'.gpr .x2 = s.gpr .x2 + BitVec.ofNat 64 32 ∧ s'.gpr .x5 = s.gpr .x5 + BitVec.ofNat 64 16 ∧
      s'.gpr .x8 = s.gpr .x8 - BitVec.ofNat 64 1 := by
  arun; gpd

theorem halfAt_eq (m : Mem) (b : Addr) (i e : Nat) (he : e < 8) : halfAt m b (8 * i + e) = vhalf (m.read (b + BitVec.ofNat 64 (16 * i)) 16) e := by
  apply BitVec.eq_of_toNat_eq
  rw [show 16 * i = 2 * (8 * i) by omega_using [], MlKem.AArch64.vhalf_read_coeff _ _ _ he]
  rfl

variable (hp : wdK.pre σ)
include hp

theorem wide_ok {i : Nat} (hi : i < 16) {s : State} (h : Hw σ m1 i s) :
    WP isa (.block wide) s fun s' => Hw σ m1 (i + 1) s' ∧ s'.gpr .x8 = s.gpr .x8 - BitVec.ofNat 64 1 := by
  have hin (d : Nat) (hd : d + 16 ≤ 512) : InRegions s.wr (bA σ + BitVec.ofNat 64 d) 16 :=
    ⟨⟨bA σ, 512⟩, by rw [h.wr, hp.2.1]; simp, Offset.contains_base _ hd (by omega_using [hd])⟩
  have hin' : InRegions (s.rd ++ s.wr) (bA σ + BitVec.ofNat 64 (256 + 16 * i)) 16 := by
    obtain ⟨r, hr, hc⟩ := hin (256 + 16 * i) (by omega_using [hi]); exact ⟨r, List.mem_append_right _ hr, hc⟩
  unfold wide
  refine MlKem.AArch64.wp_ldrq (by decide) ((BitVec.add_zero _).trans h.x5) hin' fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => wp_vop rfl fun s5 h5 =>
    wp_vop rfl fun s6 h6 => wp_vop rfl fun s7 h7 => wp_vop rfl fun s8 h8 => ?_
  have hx2 : s8.gpr .x2 = bA σ + BitVec.ofNat 64 (32 * i) := by rw [h8.gpr, h7.gpr, h6.gpr, h5.gpr, h4.gpr, h3.gpr, h2.gpr, h1.gpr, h.x2]
  have hm8 : s8.mem = s.mem := by rw [h8.mem, h7.mem, h6.mem, h5.mem, h4.mem, h3.mem, h2.mem, h1.mem]
  have g8 := (((((((chgGv h1.chg).trans (chgGv h2.chg)).trans (chgGv h3.chg)).trans (chgGv h4.chg)).trans (chgGv h5.chg)).trans (chgGv h6.chg)).trans (chgGv h7.chg)).trans (chgGv h8.chg)
  have hby (e : Nat) (he : e < 16) : vbyte (s2.v .v0) e = Sg σ (16 * i + e + 1) - sumB (fun i => ng (cn σ i)) 256 := by
    rw [h2.v, vbyte_map2 _ _ _ he, h1.v, vbyte_read _ _ he, h1.get .v2, h.v2 e he, Offset.add_add, Nat.add_assoc 256, h.sums _ (by omega_using [hi, he]) (by omega_using [])]
  have hfl (j : Nat) (hj : j < 256) : BitVec.ofNat 8 (flips (cn σ) j 256) = Sg σ (j + 1) - sumB (fun i => ng (cn σ i)) 256 := by
    rw [flips_byte, Nat.min_eq_right (by omega_using [hj])]
  have hle (j : Nat) : flips (cn σ) j 256 ≤ 60 := Nat.le_trans (flips_le _ _ _) hp.2.2.2.2.2.1.len
  have hB := hp.2.2.2.2.2.2.1
  have hD := hp.2.2.2.2.2.2.2
  have h70 : s2.v .v7 = 0 := by rw [h2.get .v7, h1.get .v7, h.v7]
  have hlo (e : Nat) (he : e < 8) : (vhalf (s8.v .v4) e).toNat = hw σ (16 * i + e) := by
    rw [h8.get .v4, h7.get .v4, h6.v, MlKem.AArch64.Ntt16.vhalf_ofVHalves _ he]
    refine half_val hB hD (hle _) (P := Sg σ (16 * i + e + 1)) (N := sumB (fun i => ng (cn σ i)) 256) ?_ (hfl _ (by omega_using [hi, he])) ?_ ?_
    · rw [h5.get .v1, h4.get .v1, h3.v, h70, (VG.Proof.MlKem.AArch64.Cbd16.half_zip_zero _ he).1, hby e (by omega_using [he])]
    · rw [h5.v, h4.get .v3, h3.get .v3, h2.get .v3, h1.get .v3, h.v3 e he]
    · rw [h5.get .v5, h4.get .v5, h3.get .v5, h2.get .v5, h1.get .v5, h.v5 e he]
  have hhi (e : Nat) (he : e < 8) : (vhalf (s8.v .v6) e).toNat = hw σ (16 * i + (8 + e)) := by
    rw [h8.v, MlKem.AArch64.Ntt16.vhalf_ofVHalves _ he]
    refine half_val hB hD (hle _) (P := Sg σ (16 * i + (8 + e) + 1)) (N := sumB (fun i => ng (cn σ i)) 256) ?_ (hfl _ (by omega_using [hi, he])) ?_ ?_
    · rw [h7.get .v0, h6.get .v0, h5.get .v0, h4.v, h3.get .v0, h3.get .v7, h70, (VG.Proof.MlKem.AArch64.Cbd16.half_zip_zero _ he).2, hby (8 + e) (by omega_using [he])]
    · rw [h7.v, h6.get .v3, h5.get .v3, h4.get .v3, h3.get .v3, h2.get .v3, h1.get .v3, h.v3 e he]
    · rw [h7.get .v5, h6.get .v5, h5.get .v5, h4.get .v5, h3.get .v5, h2.get .v5, h1.get .v5, h.v5 e he]
  refine wp_stpq (by decide) ((BitVec.add_zero _).trans hx2) (by rw [g8.wr]; exact hin _ (by omega_using [hi])) (by rw [g8.wr, Offset.add_add]; exact hin _ (by omega_using [hi])) fun s9 h9 => ?_
  refine WP.mono (wend_ok s9) fun s' ⟨k, e2, e5, e8⟩ => ?_
  have hm := h9.mem
  rw [hm8, Offset.add_add] at hm
  have hf : Frame [⟨bA σ + BitVec.ofNat 64 (32 * i), 32⟩] s.mem s'.mem := by
    rw [k.mem, hm]
    exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ (Offset.contains _ (Nat.le_refl _) (by omega_using []) (by omega_using [hi]))).write
      (List.mem_singleton_self _) _ (Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [hi]))
  have gv (r : VReg) (hr : r ∈ [VReg.v2, .v3, .v5, .v7]) : s'.v r = s.v r := by
    rw [k.v, h9.v, g8.v r (by revert r; decide)]
  have g9 : s9.gpr = s8.gpr := h9.gpr
  refine ⟨⟨by rw [e2, g9, hx2, Offset.add_add, Nat.mul_succ], by rw [e5, g9, g8.gpr _ (by decide), h.x5, Offset.add_add, Nat.mul_succ, Nat.add_assoc],
    by rw [gv _ (by decide)]; exact h.v2, by rw [gv _ (by decide)]; exact h.v3, by rw [gv _ (by decide)]; exact h.v5, by rw [gv _ (by decide), h.v7],
    fun j hj => ?_, fun j hj hj' => ?_, h.fr.trans (hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hi])⟩),
    by rw [k.rd, h9.rd, g8.rd, h.rd], by rw [k.wr, h9.wr, g8.wr, h.wr], by rw [k.sp, h9.sp, g8.sp, h.sp]⟩, by rw [e8, g9, g8.gpr _ (by decide)]⟩
  · by_cases c : j < 16 * i
    · rw [← h.out j c]
      refine congrArg BitVec.toNat (hf.readW (r := ⟨bA σ, 32 * i⟩) (Offset.contains_base _ (by omega_using [c]) (by omega_using [c, hi]))
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint _ (Nat.le_refl _) (by omega_using [hi])) (by decide))
    · rw [k.mem, hm]
      obtain ⟨e, rfl⟩ : ∃ e, j = 16 * i + e := ⟨j - 16 * i, by omega_using [c]⟩
      have he : e < 16 := by omega_using [hj]
      by_cases c8 : e < 8
      · rw [← hlo e c8, show 16 * i + e = 8 * (2 * i) + e by omega_using [], halfAt_eq _ _ _ _ c8, show 16 * (2 * i) = 32 * i by omega_using [],
          Mem.read_write_sep (Offset.sep _ (by omega_using []) (by omega_using [hi]) (by omega_using [hi])) (by decide)]
        exact congrArg (fun x => (vhalf x e).toNat) (Mem.readW_writeW_self s.mem _ 16 _ (by decide))
      · obtain ⟨e, rfl⟩ : ∃ d, e = 8 + d := ⟨e - 8, by omega_using [c8]⟩
        have he : e < 8 := by omega_using [he]
        rw [← hhi e he, show 16 * i + (8 + e) = 8 * (2 * i + 1) + e by omega_using [], halfAt_eq _ _ _ _ he, show 16 * (2 * i + 1) = 32 * i + 16 by omega_using []]
        exact congrArg (fun x => (vhalf x e).toNat) (Mem.readW_writeW_self _ _ 16 _ (by decide))
  · rw [← h.sums j hj (by omega_using [hj'])]
    refine hf _ fun r hr hc => ?_
    rw [List.mem_singleton.mp hr] at hc
    have hc : (bA σ + BitVec.ofNat 64 (256 + j) - (bA σ + BitVec.ofNat 64 (32 * i))).toNat + 1 ≤ 32 := hc
    rw [Offset.sub_toNat _ (by omega_using [hj', hi]) (by omega_using [hj])] at hc
    omega_using [hc, hj', hi]

omit hp in
theorem mid_ok (s : State) (hw : InRegions s.wr (s.gpr .x1) 4) : WP isa (.block [.movz .x .x6 768 0, .str .w .x6 .x1 0]) s fun s' =>
    (∀ r, r ∉ [Reg.x6] → s'.gpr r = s.gpr r) ∧ s'.v = s.v ∧ s'.mem = s.mem.writeW (s.gpr .x1) (768 : BitVec 32) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  arun [reduceExec, addr, State.store, hw, Option.bind_some]
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [hr, ite_false]
  · and_intros <;> rfl

omit hp in
theorem mid2_ok (s : State) : WP isa (.block [.addImm .x .x5 .x2 256, .movz .x .x8 16 0]) s fun s' =>
    Gp [.x5, .x8] s s' ∧ s'.gpr .x5 = s.gpr .x2 + BitVec.ofNat 64 256 ∧ s'.gpr .x8 = BitVec.ofNat 64 16 := by
  arun; gpd

/-- After the search. -/
theorem last_ok {s : State} (h : Gr σ 4 s) : WP isa (.block [.movz .x .x6 768 0, .str .w .x6 .x1 0, .vop (.addv .b16 .v2 .v2), .vop (.dupE .b16 .v2 .v2 0), .vop (.dup .h8 .v3 .x3),
      .vop (.dup .h8 .v5 .x4), .addImm .x .x5 .x2 256, .movz .x .x8 16 0]) s fun s' =>
    ∃ m1, (Frame [⟨wA σ, 244⟩, ⟨bA σ, 512⟩] σ.mem m1 ∧ (∀ k < (ofs σ 256).length, (coeffAt m1 (wA σ) k).toNat = (ofs σ 256).getD k 0) ∧
      (coeffAt m1 (wA σ) (ofs σ 256).length).toNat = 768) ∧ Hw σ m1 0 s' ∧ s'.gpr .x8 = BitVec.ofNat 64 16 := by
  have hL := ofs_len hp (Nat.le_refl 256)
  have hx := h.wo.x1
  have hc : (⟨wA σ, 244⟩ : Region).Contains (coeffAddr (wA σ) (ofs σ 256).length) 4 := Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL])
  rw [show ∀ l : List Instr, Instr.movz .x .x6 768 0 :: .str .w .x6 .x1 0 :: l = [.movz .x .x6 768 0, .str .w .x6 .x1 0] ++ l from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (mid_ok s ⟨_, by rw [h.fx.wr, hp.2.1]; exact List.mem_cons_self .., by rw [hx]; exact hc⟩) fun s1 ⟨g1, v1, m1, r1, w1, p1⟩ => ?_
  refine wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => wp_vop rfl fun s5 h5 => WP.mono (mid2_ok s5) fun s6 ⟨k, e5, e8⟩ => ?_
  have g := (((((chgGv h2.chg).trans (chgGv h3.chg)).trans (chgGv h4.chg)).trans (chgGv h5.chg)).trans k.gv)
  have hf : Frame [⟨wA σ, 244⟩] s.mem s1.mem := by
    rw [m1, hx]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ hc
  have pf := h.pf.frame hp (n := 16) (Nat.le_refl 16) hf v1
  have g5 : s5.gpr = s1.gpr := by rw [h5.gpr, h4.gpr, h3.gpr, h2.gpr]
  refine ⟨s1.mem, ⟨h.fx.fr.trans (hf.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp), fun j hj => ?_, ?_⟩, ⟨?_, ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj _ => ?_, ?_, ?_, ?_, ?_⟩, e8⟩
  · rw [m1, hx, coeffAt_writeW_ne _ _ (by rw [n_eq]; omega_using [hj, hL]) (by rw [n_eq]; omega_using [hL]) (Nat.ne_of_lt hj)]
    exact h.wo.out j hj
  · rw [m1, hx, coeffAt_writeW_self]; rfl
  · rw [k.gpr _ (by decide), g5, g1 _ (by decide), h.fx.x2]; exact (BitVec.add_zero _).symm
  · rw [e5, g5, g1 _ (by decide), h.fx.x2]
  · rw [k.v, h5.get .v2, h4.get .v2, h3.v, dup_addv h2.v he, v1, sumB_congr h.pf.v2]
    exact sum_ng σ
  · rw [k.v, h5.get .v3, h4.v, MlKem.AArch64.Ntt16.vhalf_ofVHalves _ he, h3.gpr, h2.gpr, g1 _ (by decide), h.fx.x3]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
  · rw [k.v, h5.v, MlKem.AArch64.Ntt16.vhalf_ofVHalves _ he, h4.gpr, h3.gpr, h2.gpr, g1 _ (by decide), h.fx.x4]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
  · rw [g.v _ (by decide), v1, h.cs.v7]
  · rw [g.mem]; exact pf.out j hj
  · rw [g.mem]; exact Frame.refl _ _
  · rw [g.rd, r1, h.fx.rd]
  · rw [g.wr, w1, h.fx.wr]
  · rw [g.sp, p1, h.fx.sp]

omit hp in
theorem start1_ok (s : State) : WP isa (.block [.addImm .x .x5 .x2 256, .movz .x .x8 256 0, .movz .x .x10 256 0]) s fun s' =>
    Gp [.x5, .x8, .x10] s s' ∧ s'.gpr .x5 = s.gpr .x2 + BitVec.ofNat 64 256 ∧ s'.gpr .x8 = BitVec.ofNat 64 256 ∧ s'.gpr .x10 = 256 := by
  arun; gpd

omit hp in
theorem bits_const : ∀ e < 16, vbyte (ofVDwords (0x8040201008040201 : BitVec 64) 0x8040201008040201) e = BitVec.ofNat 8 (2 ^ (e % 8)) := by decide +kernel

omit hp in
theorem init_ok (s : State) : WP isa (.block (Impl.Mont.AArch64.const64 .x6 0x8040201008040201 ++ ([.vop (.dup .d2 .v6 .x6), .vop (.movi0 .v7), .vop (.movi0 .v2), .vop (.movi0 .v4),
      .addImm .x .x5 .x2 256, .movz .x .x8 256 0, .movz .x .x10 256 0] : List Instr))) s (Gr s 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (Proof.Mont.AArch64.const64_run s .x6 0x8040201008040201) fun s0 e0 => ?_
  have g0 : Gp [.x6] s s0 := by rw [e0]; gpd
  have h6 : s0.gpr .x6 = 0x8040201008040201 := by rw [e0, RegUpd.gpr_write]; rfl
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => WP.mono (start1_ok s4) fun s5 ⟨k, e5, e8, e10⟩ => ?_
  have g := (((((g0.gv.trans (chgGv h1.chg)).trans (chgGv h2.chg)).trans (chgGv h3.chg)).trans (chgGv h4.chg)).trans k.gv)
  have gr (r : Reg) (hr : r ∉ [Reg.x6]) : s4.gpr r = s.gpr r := by rw [h4.gpr, h3.gpr, h2.gpr, h1.gpr, g0.gpr r hr]
  refine ⟨⟨by rw [g.mem]; exact Frame.refl _ _, g.rd, g.wr, g.sp, g.gpr _ (by decide), g.gpr _ (by decide), g.gpr _ (by decide)⟩,
    ⟨(g.gpr _ (by decide)).trans (BitVec.add_zero _).symm, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    ⟨(g.gpr _ (by decide)).trans (BitVec.add_zero _).symm, by rw [e5, gr _ (by decide)], e8, e10, ?_, ?_⟩, ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun e he => ?_, fun e he => ?_⟩⟩
  · rw [k.v, h4.get .v6, h3.get .v6, h2.get .v6, h1.v, h6]; exact bits_const
  · rw [k.v, h4.get .v7, h3.get .v7, h2.v]
  · rw [k.v, h4.get .v2, h3.v]; exact vbyte_zero
  · rw [k.v, h4.v]; exact vbyte_zero

end Wd

theorem windows_correct (s : State) (hs : wdK.pre s) : ∃ t s', Exec isa windows s t s' ∧ abiPreserved s s' ∧ wdK.post s s' := by
  have hW : WP isa windows s (wdK.post s) :=
    WP.seq (WP.mono (Wd.init_ok s) fun u h => WP.seq (WP.mono (Wd.groups_ok hs h) fun u h => WP.seq (WP.mono (Wd.last_ok hs h) fun u ⟨m1, ⟨_, h1, h2⟩, h, h8⟩ =>
      WP.mono (wp_countdown (cnt := .x8) (by decide) (by decide) (fun i u => Wd.Hw s m1 i u) (fun i hi u hu _ => Wd.wide_ok hs hi hu) h h8) fun u hu => ?_)))
  · obtain ⟨t, s', he, h⟩ := hW
    exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of rfl (by decide +kernel) he (by decide +kernel), h⟩
  · have hL := Wd.ofs_len hs (Nat.le_refl 256)
    have hc (k : Nat) (hk : k ≤ 60) : coeffAt u.mem (s.gpr .x1) k = coeffAt m1 (s.gpr .x1) k := by
      rw [coeffAt_eq, coeffAt_eq]
      exact congrArg _ (hu.fr.readW (r := ⟨s.gpr .x1, 244⟩) (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk]))
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact hs.2.2.2.2.1) (by decide))
    exact ⟨fun k hk => by rw [hc k (Nat.le_trans (Nat.le_of_lt hk) hL)]; exact h1 k hk, by rw [hc _ hL]; exact h2, fun j hj => hu.out j hj⟩

/-! ### Constant time -/

namespace Wd

theorem co_pub {σ₁ σ₂ : State} (h : wdK.pub σ₁ σ₂) : ∀ i < 256, co σ₁ i = co σ₂ i := by
  have hb := h.2.2.2.2.2.2
  rw [Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map, ← h.1] at hb
  have hb := List.map_inj_left.mp hb
  intro i hi
  rw [co, co, coeffAt_eq, coeffAt_eq, cA, cA, ← h.1]
  refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
  rw [coeffAddr, Offset.add_add]
  exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))

theorem ofs_pub {σ₁ σ₂ : State} (h : wdK.pub σ₁ σ₂) : ∀ i ≤ 256, ofs σ₁ i = ofs σ₂ i
  | 0, _ => rfl
  | i + 1, hi => by
    have e : cn σ₁ i = cn σ₂ i := congrArg BitVec.toNat (co_pub h i hi)
    rw [ofs, ofs, winOffs, winOffs, e]; exact congrArg (· ++ _) (ofs_pub h i (Nat.le_of_lt hi))

/-- States of two runs in which `I` holds. -/
abbrev RW (I : State → State → Prop) : State → State → Prop := Rel2 wdK.pre wdK.pub I

theorem spE {σ₁ σ₂ x y : State} (h : wdK.pub σ₁ σ₂) (h₁ : x.sp = σ₁.sp) (h₂ : y.sp = σ₂.sp) : x.sp = y.sp := by
  rw [h₁, h₂, h.2.2.2.2.2.1]

theorem Bl.pub {σ₁ σ₂ x y : State} {g p : Nat} (hg : g < 4) (hp : p ≤ 64) (h : wdK.pub σ₁ σ₂) (h₁ : Bl σ₁ g p x) (h₂ : Bl σ₂ g p y) :
    x.sp = y.sp ∧ x.gpr .x6 = y.gpr .x6 ∧ x.gpr .x0 = y.gpr .x0 ∧ x.gpr .x1 = y.gpr .x1 := by
  refine ⟨spE h h₁.fx.sp h₂.fx.sp, BitVec.eq_of_getLsbD_eq fun i hi => ?_, by rw [h₁.cs.x0, h₂.cs.x0, cA, cA, h.1],
    by rw [h₁.wo.x1, h₂.wo.x1, wA, wA, h.2.1, ofs_pub h _ (by omega_using [hg, hp])]⟩
  rw [h₁.x6 i hi, h₂.x6 i hi, nz, nz, co_pub h _ (by omega_using [hg, hi])]

theorem nil_eq {x y : State} : ∀ r ∈ ([] : List Reg), x.gpr r = y.gpr r := fun _ h => absurd h List.not_mem_nil

theorem offs1_ct {g : Nat} (hg : g < 4) : RelCT isa (RW fun σ s => Bl σ g 0 s ∧ s.gpr .x6 ≠ 0) (.loop (.block offBody) (.nonzero .x .x6)) (RW fun σ => Dn σ g) := by
  refine RelCT.mono (RelCT.loop (M := isa) (Q := RW fun σ => Dn σ g) (fun n x y => ∃ p ≤ 64, n = 64 - p ∧ RW (fun σ s => Bl σ g p s ∧ s.gpr .x6 ≠ 0) x y)
    (fun n => ?_) 64) (fun x y h => ⟨0, by decide, rfl, h⟩) fun _ _ h => h
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨p, hp', hn, hr⟩ e₁ e₂
  have ht := (taintRel [.x6, .x0, .x1] (P := RW fun σ s => Bl σ g p s ∧ s.gpr .x6 ≠ 0) (c := .block offBody) (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ => by
    obtain ⟨z, a, b, c⟩ := Bl.pub hg hp' q h₁.1 h₂.1
    refine ⟨z, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> with_reducible assumption) (by taint_decide)) _ _ _ _ _ _ hr e₁ e₂
  obtain ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, n₁⟩, h₂, n₂⟩ := hr
  obtain ⟨_, ea, _, _⟩ := Bl.pub hg hp' q h₁ h₂
  obtain ⟨hl, hle, _⟩ := h₁.ctz n₁
  obtain ⟨_, u₁, f₁, g₁⟩ := off_ok p₁ hg h₁ n₁
  obtain ⟨_, u₂, f₂, g₂⟩ := off_ok p₂ hg h₂ n₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  rw [← ea] at g₂
  obtain ⟨_, ea', _, _⟩ := Bl.pub hg hl q g₁ g₂
  have w₁ := MlKem.AArch64.eval_nonzero s₁' .x6
  have w₂ := MlKem.AArch64.eval_nonzero s₂' .x6
  rw [← ea'] at w₂
  refine ⟨ht.1, w₁.trans w₂.symm, fun hc => ?_, fun hc => ?_⟩
  · rw [w₁, Option.some.injEq, bne_eq_false_iff_eq] at hc
    exact ⟨σ₁, σ₂, p₁, p₂, q, g₁.done hl hc, g₂.done hl (ea' ▸ hc)⟩
  · rw [w₁, Option.some.injEq, bne_iff_ne] at hc
    exact ⟨64 - ((s₁.gpr .x6).ctz.toNat + 1), by omega_using [hl, hle, hn], _, hl, rfl, σ₁, σ₂, p₁, p₂, q, ⟨g₁, hc⟩, g₂, ea' ▸ hc⟩

theorem zero_ev (s : State) : isa.eval (.zero .x .x6) s = some (s.gpr .x6 == 0) := by simp [eval, State.read]

theorem group_ct {g : Nat} (hg : g < 4) : RelCT isa (RW fun σ => Gr σ g) offs (RW fun σ => Gr σ (g + 1)) := by
  refine RelCT.seq (relInv (I' := fun σ => Bl σ g 0) (fun _ _ hp h => bits_ok hp hg h) (taintRel [.x0, .x5] (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ =>
      ⟨spE q h₁.fx.sp h₂.fx.sp, fun r hr => ?_⟩) (by taint_decide)))
    (RelCT.seq (R := RW fun σ => Dn σ g) (RelCT.ite (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ => ?_) ?_ ?_)
      (relInv (fun _ _ _ h => gend_ok hg h) (taintRel [] (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ => ⟨spE q h₁.fx.sp h₂.fx.sp, nil_eq⟩) (by taint_decide))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.cs.x0, h₂.cs.x0, cA, cA, q.1]
    · rw [h₁.cs.x5, h₂.cs.x5, bA, bA, q.2.2.1]
  · rw [zero_ev, zero_ev, (Bl.pub hg (by decide) q h₁ h₂).2.1]
  · intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩, hc⟩ e₁ e₂
    have ht := (taintRel [] (P := fun x y => x.sp = y.sp) (c := .block []) (fun _ _ h => ⟨h, nil_eq⟩) (by taint_decide)) _ _ _ _ _ _ (spE q h₁.fx.sp h₂.fx.sp) e₁ e₂
    rw [zero_ev, Option.some.injEq, beq_iff_eq] at hc
    have hc' := (Bl.pub hg (by decide) q h₁ h₂).2.1.symm.trans hc
    obtain ⟨_, u₁, f₁, g₁⟩ := WP.block_nil (M := isa) (Q := Dn σ₁ g) (h₁.done (by decide) hc)
    obtain ⟨_, u₂, f₂, g₂⟩ := WP.block_nil (M := isa) (Q := Dn σ₂ g) (h₂.done (by decide) hc')
    obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
    obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
    exact ⟨ht.1, σ₁, σ₂, p₁, p₂, q, g₁, g₂⟩
  · refine RelCT.mono (offs1_ct hg) (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩, hc⟩ => ?_) fun _ _ h => h
    rw [zero_ev, Option.some.injEq, beq_eq_false_iff_ne] at hc
    exact ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, hc⟩, h₂, (Bl.pub hg (by decide) q h₁ h₂).2.1 ▸ hc⟩

theorem groups_ct : RelCT isa (RW fun σ => Gr σ 0) (.loop offs (.nonzero .x .x8)) (RW fun σ => Gr σ 4) := by
  refine RelCT.mono (RelCT.loop (M := isa) (Q := RW fun σ => Gr σ 4) (fun n x y => ∃ g, (n = 4 - g ∧ g < 4) ∧ RW (fun σ => Gr σ g) x y)
    (fun n => RelCT.exists_ fun g => ?_) 4) (fun x y h => ⟨0, ⟨rfl, by decide⟩, h⟩) fun _ _ h => h
  by_cases hg : n = 4 - g ∧ g < 4
  swap
  · exact RelCT.of_false fun _ _ h => hg h.1
  obtain ⟨rfl, hg⟩ := hg
  refine RelCT.mono (group_ct hg) (fun _ _ h => h.2) fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ?_
  have h8 : ∀ g < 4, g + 1 ≠ 4 → (BitVec.ofNat 64 (256 - 64 * (g + 1)) != 0) = true := by decide
  have e₁ := (MlKem.AArch64.eval_nonzero x .x8).trans (by rw [h₁.cs.x8])
  have e₂ := (MlKem.AArch64.eval_nonzero y .x8).trans (by rw [h₂.cs.x8])
  refine ⟨e₁.trans e₂.symm, fun hc => ?_, fun hc => ?_⟩
  · by_cases c : g + 1 = 4
    · rw [c] at h₁ h₂; exact ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
    · rw [e₁, h8 g hg c] at hc; cases hc
  · by_cases c : g + 1 = 4
    · rw [e₁, c] at hc; cases hc
    · exact ⟨4 - (g + 1), by omega_using [hg], g + 1, ⟨rfl, by omega_using [hg, c]⟩, σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩

end Wd

open Wd hiding Gr in
theorem windows_ct : ConstantTime isa wdK.pre wdK.pub windows := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ => Wd.Gr σ 0) (fun σ s _ h => by rw [h]; exact Wd.init_ok σ)
      (taintRel [] (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ => ⟨by rw [h₁, h₂, q.2.2.2.2.2.1], nil_eq⟩) (by taint_decide)))
    (RelCT.seq Wd.groups_ct (taintRel [.x1, .x2] (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ => ⟨spE q h₁.fx.sp h₂.fx.sp, fun r hr => ?_⟩) (by taint_decide))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [h₁.wo.x1, h₂.wo.x1, Wd.wA, Wd.wA, q.2.1, Wd.ofs_pub q _ (by decide)]
  · rw [h₁.fx.x2, h₂.fx.x2, q.2.2.1]

/-- A state that satisfies the preconditions. -/
def wsat : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, 1024⟩]
  wr := [⟨0x2000, 244⟩, ⟨0x3000, 512⟩]

theorem windows_verified : Verified AArch64.target windows (Proof.MlDsa.pairWindowsContract AArch64.abi) :=
  Verified.of_correct windows_correct windows_ct {
    pre := by sig_implies_pre [Proof.MlDsa.pairWindowsContract, Proof.MlDsa.pairWindowsSig, wdK, AArch64.abi, AArch64.argRegs]
    post := by sig_implies_post [Proof.MlDsa.pairWindowsContract, Proof.MlDsa.pairWindowsSig, wdK, AArch64.abi, AArch64.argRegs]
    pub := by sig_implies_pub [Proof.MlDsa.pairWindowsContract, Proof.MlDsa.pairWindowsSig, wdK, AArch64.abi, AArch64.argRegs]
    sat := by
      refine ⟨wsat, ?_⟩
      sig_pre [Proof.MlDsa.pairWindowsContract, Proof.MlDsa.pairWindowsSig, wdK, AArch64.abi, AArch64.argRegs]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨fun i _ => .inl (by simp only [coeffAt, Mem.readW, Proof.MlDsa.Round.read_zero]; decide), by
            rw [show (fun i => (coeffAt (fun _ => 0) 0x1000 i).toNat) = fun _ => 0 from
              funext fun i => by simp only [coeffAt, Mem.readW, Proof.MlDsa.Round.read_zero]; decide, SmallBits.winOffs_zero]; decide⟩ }

/-! ## `vg_mldsa_small_table{2,4}` -/

open VG.Proof.MlDsa.SmallBits

/-- A byte of `y`, below 16, moved to the upper half. -/
theorem byte_shl {y : BitVec 64} (h : ∀ k < 8, (y.extractLsb' (8 * k) 8).toNat < 16) {k : Nat} (hk : k < 8) :
    (y <<< 4).extractLsb' (8 * k) 8 = y.extractLsb' (8 * k) 8 <<< 4 := by
  have h4 (b : BitVec 8) (hb : b.toNat < 16) (i : Nat) (hi : 4 ≤ i) : b.getLsbD i = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (n := 2) (by decide) hi))
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and, Bool.true_and,
    decide_eq_true (show 8 * k + i < 64 by omega_using [hk, hi]), Bool.true_and]
  by_cases c : i < 4
  · rw [decide_eq_true c, Bool.not_true, Bool.false_and]
    by_cases k0 : k = 0
    · rw [k0, decide_eq_true (show 8 * 0 + i < 4 by omega_using [c])]; rfl
    · have := h4 _ (h (k - 1) (by omega_using [hk])) (i + 4) (Nat.le_add_left _ _)
      rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega_using [c]), Bool.true_and, show 8 * (k - 1) + (i + 4) = 8 * k + i - 4 by omega_using [k0]] at this
      rw [this, Bool.and_false]
  · rw [decide_eq_false c, decide_eq_false (show ¬ 8 * k + i < 4 by omega_using [c]), Bool.not_false, Bool.true_and, Bool.true_and, BitVec.getLsbD_extractLsb',
      decide_eq_true (show i - 4 < 8 by omega_using [hi]), Bool.true_and, Nat.add_sub_assoc (Nat.le_of_not_lt c)]

theorem nibs_or : ∀ a < 16, ∀ b < 16, (BitVec.ofNat 8 a ||| BitVec.ofNat 8 b <<< 4).toNat = a + 16 * b := by decide +kernel

/-- Two polynomials' bytes, in the halves. -/
theorem or_bytes {x y : BitVec 64} (hx : ∀ k < 8, (x.extractLsb' (8 * k) 8).toNat < 16) (hy : ∀ k < 8, (y.extractLsb' (8 * k) 8).toNat < 16) {k : Nat} (hk : k < 8) :
    ((x ||| y <<< 4).extractLsb' (8 * k) 8).toNat = (x.extractLsb' (8 * k) 8).toNat + 16 * (y.extractLsb' (8 * k) 8).toNat := by
  rw [BitVec.extractLsb'_or, byte_shl hy hk, ← nibs_or _ (hx k hk) _ (hy k hk), BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- `M` in every half of a byte. -/
abbrev mm (η : Nat) : BitVec 64 := bif η == 2 then 0x7777777777777777 else 0xffffffffffffffff

theorem half_get {a b : Nat} (ha : a < 16) : nib 0 (a + 16 * b) = a ∧ nib 1 (a + 16 * b) = b := by
  constructor
  · show (a + 16 * b) % 16 = a; omega_using [ha]
  · show (a + 16 * b) / 16 = b; omega_using [ha]

/-- The bytes that are stored. -/
theorem pair_stored {η : Nat} (hη : η = 2 ∨ η = 4) {A : BitVec 64} {F : Nat → Nat → Nat} (hF : ∀ h k, F h k < 2 ^ dd η)
    (h : ∀ k < 8, (A.extractLsb' (8 * k) 8).toNat = F 0 k + 16 * F 1 k) {k : Nat} (hk : k < 8) {i : Nat} (hi : i < 2) :
    nib i (A.extractLsb' (8 * k) 8).toNat = F i k ∧ (nib i ((mm η - A).extractLsb' (8 * k) 8).toNat : Int) = pairMax η - F i k := by
  have key : ∃ M, pairMax η = M ∧ M < 16 ∧ (mm η).toNat = rep (M + 16 * M) ∧ ∀ h k, F h k ≤ M := by
    rcases hη with rfl | rfl
    · exact ⟨7, rfl, by decide, by decide, fun h k => Nat.le_of_lt_succ (hF h k)⟩
    · exact ⟨15, rfl, by decide, by decide, fun h k => Nat.le_of_lt_succ (hF h k)⟩
  obtain ⟨M, e, hM, hm, hle⟩ := key
  have h0 := hle 0 k; have h1 := hle 1 k
  rw [sub_bytes (c := M + 16 * M) (by omega_using [hM]) hm (fun k hk => by rw [h k hk]; have := hle 0 k; have := hle 1 k; omega_arith) k hk, h k hk, e,
    show M + 16 * M - (F 0 k + 16 * F 1 k) = (M - F 0 k) + 16 * (M - F 1 k) by omega_using [h0, h1]]
  have n1 := half_get (a := F 0 k) (b := F 1 k) (by omega_using [h0, hM])
  have n2 := half_get (a := M - F 0 k) (b := M - F 1 k) (by omega_using [hM])
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
  · exact ⟨n1.1, by rw [n2.1]; omega_using [h0]⟩
  · exact ⟨n1.2, by rw [n2.2]; omega_using [h1]⟩

/-- The stores of a group. -/
def putT (η : Nat) (m : Mem) (e : Addr) (A B : BitVec 64) : Mem :=
  let m' := ((m.writeW e A).writeW (e + BitVec.ofNat 64 256) B).writeW (e + BitVec.ofNat 64 512) A
  if η = 2 then m'.writeW (e + BitVec.ofNat 64 768) (0 : BitVec 64) else m'

theorem putT_get (η : Nat) (m : Mem) (e : Addr) (A B : BitVec 64) {g j w : Nat} (hg : g < 32) (hj : j < 256) (hw : w < 4) (h3 : w = 3 → η = 2) :
    (putT η m (e + BitVec.ofNat 64 (8 * g)) A B) (e + BitVec.ofNat 64 (256 * w + j)) =
      if 8 * g ≤ j ∧ j < 8 * g + 8 then (if w = 3 then 0 else if w = 1 then B else A).extractLsb' (8 * (j - 8 * g)) 8
      else m (e + BitVec.ofNat 64 (256 * w + j)) := by
  have hi : 256 * w + j < 1024 := by omega_using [hj, hw]
  have p3 : (((m.writeW (e + BitVec.ofNat 64 (8 * g)) A).writeW (e + BitVec.ofNat 64 (8 * g) + BitVec.ofNat 64 256) B).writeW
      (e + BitVec.ofNat 64 (8 * g) + BitVec.ofNat 64 512) A) (e + BitVec.ofNat 64 (256 * w + j)) =
      if w ≠ 3 ∧ 8 * g ≤ j ∧ j < 8 * g + 8 then (if w = 1 then B else A).extractLsb' (8 * (j - 8 * g)) 8 else m (e + BitVec.ofNat 64 (256 * w + j)) := by
    rw [Offset.add_add, Offset.add_add, put1 _ _ _ (by omega_using [hg]) hi, put1 _ _ _ (by omega_using [hg]) hi, put1 _ _ _ (by omega_using [hg]) hi]
    rcases (by omega_using [hw] : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
    all_goals
      by_cases c : 8 * g ≤ j ∧ j < 8 * g + 8
      · simp (disch := omega_using [c, hg, hj]) only [ifp, ifn]
        try exact congrArg (fun t => BitVec.extractLsb' (8 * t) 8 _) (by omega_using [c])
      · simp (disch := omega_using [c, hg, hj]) only [ifp, ifn]
  unfold putT
  by_cases e2 : η = 2
  · rw [ifp e2, Offset.add_add e (8 * g) 768, put1 _ e _ (by omega_using [hg]) hi, p3]
    by_cases c : 8 * g ≤ j ∧ j < 8 * g + 8
    · by_cases w3 : w = 3
      · rw [ifp (show 8 * g + 768 ≤ 256 * w + j ∧ 256 * w + j < 8 * g + 768 + 8 by omega_using [c, w3]), ifp c, ifp w3,
          show 256 * w + j - (8 * g + 768) = j - 8 * g by omega_using [w3]]
      · rw [ifn (show ¬ (8 * g + 768 ≤ 256 * w + j ∧ 256 * w + j < 8 * g + 768 + 8) by omega_using [c, w3, hw]), ifp c, ifn w3, ifp ⟨w3, c⟩]
    · rw [ifn (show ¬ (8 * g + 768 ≤ 256 * w + j ∧ 256 * w + j < 8 * g + 768 + 8) by omega_using [c, hw, hj, hg]), ifn c, ifn (fun h => c h.2)]
  · rw [ifn e2, p3]
    have w3 : w ≠ 3 := fun h => e2 (h3 h)
    by_cases c : 8 * g ≤ j ∧ j < 8 * g + 8
    · rw [ifp c, ifp ⟨w3, c⟩, ifn w3]
    · rw [ifn c, ifn (fun h => c h.2)]

theorem putT_frame (η : Nat) {m₀ m : Mem} {e : Addr} {g : Nat} (hg : g < 32) (h : Frame [⟨e, 1024⟩] m₀ m) (A B : BitVec 64) :
    Frame [⟨e, 1024⟩] m₀ (putT η m (e + BitVec.ofNat 64 (8 * g)) A B) := by
  have hct (o : Nat) (ho : o ≤ 768) : Region.Contains ⟨e, 1024⟩ (e + BitVec.ofNat 64 (8 * g) + BitVec.ofNat 64 o) (64 / 8) := by
    rw [Offset.add_add]; exact Offset.contains_base _ (by omega_using [ho, hg]) (by omega_using [ho, hg])
  have p3 := ((h.writeW (List.mem_singleton_self _) A (by have := hct 0 (by decide); rwa [BitVec.add_zero] at this)).writeW (List.mem_singleton_self _) B
    (hct 256 (by decide))).writeW (List.mem_singleton_self _) A (hct 512 (by decide))
  unfold putT
  split
  · exact p3.writeW (List.mem_singleton_self _) _ (hct 768 (by decide))
  · exact p3

/-- The coefficients of polynomial `h`. -/
abbrev sv (η : Nat) (m : Mem) (v : Nat → Addr) (h i : Nat) : Int := (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt m (v h) (32 * dd η)) η η)[i]!

/-- The first `8 g` columns of the table. -/
def Tb (η g : Nat) (m : Mem) (e : Addr) (s : Nat → Nat → Int) : Prop :=
  (∀ w < 3, ∀ j < 8 * g, ∀ h < 2, (nib h (m (e + BitVec.ofNat 64 (256 * w + j))).toNat : Int) = pairVal η (s h) (256 * w + j)) ∧
  (η = 2 → ∀ j < 8 * g, m (e + BitVec.ofNat 64 (256 * 3 + j)) = 0)

theorem Tb.next {η : Nat} (hη : η = 2 ∨ η = 4) {m₀ m : Mem} {v : Nat → Addr} {e : Addr} {g : Nat} (hg : g < 32) {A : BitVec 64}
    (hA : ∀ k < 8, (A.extractLsb' (8 * k) 8).toNat = num m₀ (v 0 + BitVec.ofNat 64 (dd η * g)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η +
      16 * (num m₀ (v 1 + BitVec.ofNat 64 (dd η * g)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η))
    (h : Tb η g m e (sv η m₀ v)) : Tb η (g + 1) (putT η m (e + BitVec.ofNat 64 (8 * g)) A (mm η - A)) e (sv η m₀ v) := by
  refine ⟨fun w hw j hj i hi => ?_, fun h2 j hj => ?_⟩
  · rw [putT_get _ _ _ _ _ hg (by omega_using [hj, hg]) (Nat.lt_succ_of_lt hw) (fun h => absurd hw (by omega_using [h]))]
    by_cases c : 8 * g ≤ j ∧ j < 8 * g + 8
    · have hk : j - 8 * g < 8 := by omega_using [c]
      have ps := pair_stored hη (A := A) (F := fun h k => num m₀ (v h + BitVec.ofNat 64 (dd η * g)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η)
        (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) hA hk hi
      have hv := group_val (η := η) m₀ (v i) hg hk
      rw [Nat.add_sub_cancel' c.1] at hv
      rw [ifp c, ifn (Nat.ne_of_lt hw), pairVal, show (256 * w + j) / 256 = w by omega_using [c, hg], show (256 * w + j) % 256 = j by omega_using [c, hg], sv, hv]
      by_cases w1 : w = 1
      · rw [ifp w1, ifn (by omega_using [w1]), ps.2]; omega_using []
      · rw [ifn w1, ifp (by omega_using [w1, hw]), ps.1]; omega_using []
    · rw [ifn c]; exact h.1 w hw j (by omega_using [hj, c]) i hi
  · rw [putT_get _ _ _ _ _ hg (by omega_using [hj, hg]) (by decide) (fun _ => h2)]
    by_cases c : 8 * g ≤ j ∧ j < 8 * g + 8
    · rw [ifp c, ifp rfl]; exact BitVec.extractLsb'_zero ..
    · rw [ifn c]; exact h.2 h2 j (by omega_using [hj, c])

theorem Tb.tab {η : Nat} {m : Mem} {e : Addr} {s : Nat → Nat → Int} (h : Tb η 32 m e s) : Proof.MlDsa.PairTab η m e s :=
  ⟨fun i hi j hj => by
    have := h.1 (i / 256) (by omega_using [hi]) (i % 256) (Nat.mod_lt _ (by decide)) j hj
    rwa [Nat.div_add_mod] at this, fun h2 i hi => h.2 h2 i hi⟩
theorem exec_ldrb {s : State} {t n : Reg} {off : Nat} (ho : off < 4096) (h : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 1) :
    exec (.ldrb t n off) s = some (s.write .w t ((s.mem (s.gpr n + BitVec.ofNat 64 off)).setWidth 32)) := by
  simp only [exec, addr, Nat.mod_one, ho, and_self, ite_true, Option.bind_some, State.load, h, Option.map_some, VG.Proof.MlKem.AArch64.read_one]

theorem or3 (a b c : BitVec 8) : ((a.setWidth 32).setWidth 64 ||| (b.setWidth 32).setWidth 64 <<< 8 ||| (c.setWidth 32).setWidth 64 <<< 16 : BitVec 64).toNat =
    a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat := by
  have w (x : BitVec 8) : (x.setWidth 32).setWidth 64 = x.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 8 < 2 ^ 32))]
  have e (x : BitVec 8) {n : Nat} (hn : n ≤ 16) : (x.setWidth 64 <<< n).toNat = x.toNat <<< n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right x.isLt (Nat.two_pow_pos _))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_using [hn])))
  have ha := a.isLt; have hb := b.isLt
  rw [w, w, w, BitVec.toNat_or, BitVec.toNat_or, e b (by decide), e c (by decide), BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide)),
    Nat.or_comm a.toNat, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega_using [ha, hb]), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega_using []


/-- The two pointers and the registers their coefficients go to. -/
def Pd (p d : Reg) : Prop := (p = .x0 ∧ d = .x7) ∨ (p = .x1 ∧ d = .x8)

theorem spr_ok (n : Nat) (hn : n < 64) {d m : Reg} (hd : d = .x7 ∨ d = .x8) (hm : m ≠ d ∧ m ≠ .x9) (s : State) : WP isa (.block (spr d n m)) s fun s' =>
    Gp [d, .x9] s s' ∧ s'.gpr d = (s.gpr d ||| s.gpr d <<< n) &&& s.gpr m := by
  unfold spr
  rcases hd with rfl | rfl
  all_goals
    arun [hn, hm.1, hm.2]
    gpd

/-- The load of a group of bytes. -/
theorem bits2_ok {p d : Reg} (hpd : Pd p d) (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr p) 3) : WP isa (.block (bits 2 p d)) s fun s' =>
    Gp [d, .x9, .x10, p] s s' ∧ (s'.gpr d).toNat = num s.mem (s.gpr p) 3 ∧ s'.gpr p = s.gpr p + BitVec.ofNat 64 3 := by
  have r (k : Nat) (hk : k < 3) : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 k) 1 := by
    obtain ⟨r, h, h'⟩ := hr; exact ⟨r, h, contains_off h' hk⟩
  have r0 := r 0 (by decide); have r1 := r 1 (by decide); have r2 := r 2 (by decide)
  rw [BitVec.add_zero] at r0
  simp only [bits, beq_self_eq_true, Bool.cond_true]
  rcases hpd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    arun [exec_ldrb, r0, r1, r2]
    refine ⟨by gpd, ?_⟩
    rw [or3, num_succ, num_succ, num_succ, BitVec.add_assoc, show (1 : Addr) + 1 = 2 from rfl]
    show _ + 2 ^ 8 * (s.mem (_ + 1)).toNat + 2 ^ 16 * (s.mem (_ + 2)).toNat = _ + 2 ^ 8 * (_ + 2 ^ 8 * (_ + 2 ^ 8 * 0))
    omega_using []

theorem bits4_ok {p d : Reg} (hpd : Pd p d) (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr p) 4) : WP isa (.block (bits 4 p d)) s fun s' =>
    Gp [d, .x9, .x10, p] s s' ∧ (s'.gpr d).toNat = num s.mem (s.gpr p) 4 ∧ s'.gpr p = s.gpr p + BitVec.ofNat 64 4 := by
  rw [show bits 4 p d = [.ldr .w d p 0, .addImm .x p p 4] from rfl]
  rcases hpd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    arun [hr]
    refine ⟨by gpd, ?_⟩
    rw [num4, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    rfl

/-- The constants of `smallTable η`. -/
structure Cts (η : Nat) (s : State) : Prop where
  x3 : s.gpr .x3 = bif η == 2 then 0x00000fff00000fff else 0x0000ffff0000ffff
  x4 : s.gpr .x4 = bif η == 2 then 0x003f003f003f003f else 0x00ff00ff00ff00ff
  x5 : s.gpr .x5 = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f
  x6 : s.gpr .x6 = mm η

theorem Cts.keep {η : Nat} {s s' : State} (h : Cts η s) (hg : ∀ r ∈ [Reg.x3, .x4, .x5, .x6], s'.gpr r = s.gpr r) : Cts η s' :=
  ⟨(hg _ (by simp)).trans h.x3, (hg _ (by simp)).trans h.x4, (hg _ (by simp)).trans h.x5, (hg _ (by simp)).trans h.x6⟩

theorem spread_ok {η : Nat} (hη : η = 2 ∨ η = 4) {p d : Reg} (hpd : Pd p d) {s : State} (hc : Cts η s) (hr : InRegions (s.rd ++ s.wr) (s.gpr p) (dd η)) :
    WP isa (.block (spread η p d)) s fun s' => Gp [d, .x9, .x10, p] s s' ∧ s'.gpr p = s.gpr p + BitVec.ofNat 64 (dd η) ∧
      ∀ k < 8, ((s'.gpr d).extractLsb' (8 * k) 8).toNat = num s.mem (s.gpr p) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η := by
  have hd : d = .x7 ∨ d = .x8 := by rcases hpd with h | h; exacts [.inl h.2, .inr h.2]
  have hpn : p ∉ [d, .x9] := by rcases hpd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hs35 : ∀ m ∈ [Reg.x3, .x4, .x5], m ∉ [d, .x9, .x10, p] := by rcases hpd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have step {n : Nat} {m : Reg} {M : BitVec 64} {q q' : Nat → Bool} {f f' : Nat → Nat} (hn : n < 64) (hm : m ∈ [Reg.x3, .x4, .x5])
      (hM : s.gpr m = M) (hc : sprOk n M q q' f f' = true) {u : State} {x : BitVec 64} (g : Gp [d, .x9, .x10, p] s u)
      (hb : Bits q f (u.gpr d) x) : WP isa (.block (spr d n m)) u fun v => Gp [d, .x9, .x10, p] s v ∧ v.gpr p = u.gpr p ∧ Bits q' f' (v.gpr d) x := by
    have hm := hs35 m hm
    refine WP.mono (spr_ok n hn hd ⟨fun e => hm (by simp [e]), fun e => hm (by simp [e])⟩ u) fun v ⟨k, h⟩ => ⟨(g.trans k).mono (by simp), k.gpr _ hpn, by
      rw [h, g.gpr _ hm, hM]; exact spr_bits hb hc⟩
  rcases hη with rfl | rfl
  · rw [show spread 2 p d = bits 2 p d ++ (spr d 20 .x3 ++ (spr d 10 .x4 ++ spr d 5 .x5)) from rfl, WP.block_append_iff]
    refine WP.mono (bits2_ok hpd s hr) fun u ⟨g, h1, h2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.x3 (q' := fp 3 32) (f' := ff 3 32) (by decide) g (bits_start (d := 3) (by rw [h1]; exact num_lt _ _ _))) fun v ⟨g, h3, b⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.x4 (q' := fp 3 16) (f' := ff 3 16) (by decide) g b) fun w ⟨g, h4, b⟩ => ?_
    refine WP.mono (step (by decide) (by decide) hc.x5 (q' := fp 3 8) (f' := ff 3 8) (by decide) g b) fun x ⟨g, h5, b⟩ => ⟨g, by rw [h5, h4, h3, h2]; rfl, fun k hk => ?_⟩
    rw [fp_byte (by decide) b hk, h1]; rfl
  · rw [show spread 4 p d = bits 4 p d ++ (spr d 16 .x3 ++ (spr d 8 .x4 ++ spr d 4 .x5)) from rfl, WP.block_append_iff]
    refine WP.mono (bits4_ok hpd s hr) fun u ⟨g, h1, h2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.x3 (q' := fp 4 32) (f' := ff 4 32) (by decide) g (bits_start (d := 4) (by rw [h1]; exact num_lt _ _ _))) fun v ⟨g, h3, b⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.x4 (q' := fp 4 16) (f' := ff 4 16) (by decide) g b) fun w ⟨g, h4, b⟩ => ?_
    refine WP.mono (step (by decide) (by decide) hc.x5 (q' := fp 4 8) (f' := ff 4 8) (by decide) g b) fun x ⟨g, h5, b⟩ => ⟨g, by rw [h5, h4, h3, h2]; rfl, fun k hk => ?_⟩
    rw [fp_byte (by decide) b hk, h1]; rfl

/-- Only the registers `rs` and the memory change. -/
structure Gm (rs : List Reg) (m : Mem) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  mem : s'.mem = m
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

/-- `Gm` of a state that `arun` left. -/
macro "gmd" : tactic => `(tactic| (
  refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]))

/-- The rest of `tabBody`. -/
abbrev tabEnd (η : Nat) : List Instr :=
  [.lsl .x .x8 .x8 4, .logic .orr .x .x7 .x7 .x8, .sub .x .x8 .x6 .x7, .str .x .x7 .x2 0, .str .x .x8 .x2 256,
    .str .x .x7 .x2 512] ++ ((bif η == 2 then [.strz .x2 768] else []) ++ ([.addImm .x .x2 .x2 8, .subImm .x .x11 .x11 1] : List Instr))

theorem tabEnd_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hr : ∀ o ∈ [0, 256, 512, 768], InRegions s.wr (s.gpr .x2 + BitVec.ofNat 64 o) 8) :
    WP isa (.block (tabEnd η)) s fun s' => Gm [.x8, .x7, .x2, .x11] (putT η s.mem (s.gpr .x2) (s.gpr .x7 ||| s.gpr .x8 <<< 4) (s.gpr .x6 - (s.gpr .x7 ||| s.gpr .x8 <<< 4))) s s' ∧
      s'.gpr .x2 = s.gpr .x2 + BitVec.ofNat 64 8 ∧ s'.gpr .x11 = s.gpr .x11 - BitVec.ofNat 64 1 := by
  have h0 := hr 0 (by decide); have h1 := hr 256 (by decide); have h2 := hr 512 (by decide); have h3 := hr 768 (by decide)
  rw [BitVec.add_zero] at h0
  rcases hη with rfl | rfl
  · simp only [tabEnd, beq_self_eq_true, Bool.cond_true, List.cons_append, List.nil_append]
    arun [reduceExec, addr, State.store, h0, h1, h2, h3, Option.bind_some]
    gmd
  · simp only [tabEnd, show ((4 : Nat) == 2) = false from rfl, Bool.cond_false, List.cons_append, List.nil_append]
    arun [reduceExec, addr, State.store, h0, h1, h2, h3, Option.bind_some]
    gmd

/-- `smallTable η`. -/
def stK (η : Nat) : Contract isa where
  pre s := s.rd = [⟨s.gpr .x0, 32 * dd η⟩, ⟨s.gpr .x1, 32 * dd η⟩] ∧ s.wr = [⟨s.gpr .x2, 1024⟩] ∧ Region.Disjoint ⟨s.gpr .x0, 32 * dd η⟩ ⟨s.gpr .x2, 1024⟩ ∧
    Region.Disjoint ⟨s.gpr .x1, 32 * dd η⟩ ⟨s.gpr .x2, 1024⟩
  post s s' := Proof.MlDsa.PairTab η s'.mem (s.gpr .x2) (sv η s.mem fun h => if h = 0 then s.gpr .x0 else s.gpr .x1)
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.sp = s₂.sp

abbrev vA (σ : State) (h : Nat) : Addr := if h = 0 then σ.gpr .x0 else σ.gpr .x1

/-- Before group `g`. -/
structure Tbs (η : Nat) (g : Nat) (σ s : State) : Prop where
  x0 : s.gpr .x0 = σ.gpr .x0 + BitVec.ofNat 64 (dd η * g)
  x1 : s.gpr .x1 = σ.gpr .x1 + BitVec.ofNat 64 (dd η * g)
  x2 : s.gpr .x2 = σ.gpr .x2 + BitVec.ofNat 64 (8 * g)
  cts : Cts η s
  out : Tb η g s.mem (σ.gpr .x2) (sv η σ.mem (vA σ))
  fr : Frame [⟨σ.gpr .x2, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem tbs_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {g : Nat} (hg : g < 32) {s : State} (h : Tbs η g σ s) :
    WP isa (.block (tabBody η)) s fun s' => Tbs η (g + 1) σ s' ∧ s'.gpr .x11 = s.gpr .x11 - BitVec.ofNat 64 1 := by
  obtain ⟨hrd, hwr, d0, d1⟩ := hp
  have hdg : dd η * g + dd η ≤ 32 * dd η := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hg
  have hd : dd η ≤ 4 := by rcases hη with rfl | rfl <;> decide
  have hc (a : Addr) : Region.Contains ⟨a, 32 * dd η⟩ (a + BitVec.ofNat 64 (dd η * g)) (dd η) := Offset.contains_base _ hdg (by omega_using [hdg, hd])
  have hx (a : Addr) (da : Region.Disjoint ⟨a, 32 * dd η⟩ ⟨σ.gpr .x2, 1024⟩) :
      num s.mem (a + BitVec.ofNat 64 (dd η * g)) (dd η) = num σ.mem (a + BitVec.ofNat 64 (dd η * g)) (dd η) := by
    rw [num_read, num_read, h.fr.read (hc a) (fun r hr => by rw [List.mem_singleton.mp hr]; exact da) (by omega_using [hd])]
  rw [show tabBody η = spread η .x0 .x7 ++ (spread η .x1 .x8 ++ tabEnd η) from List.append_assoc _ _ _, WP.block_append_iff]
  refine WP.mono (spread_ok hη (.inl ⟨rfl, rfl⟩) h.cts ⟨⟨σ.gpr .x0, 32 * dd η⟩, by rw [h.rd, hrd]; simp, by rw [h.x0]; exact hc _⟩) fun u ⟨k1, i1, b1⟩ => ?_
  have ct1 : Cts η u := h.cts.keep fun r hr => k1.gpr r (fun h => by revert r; decide)
  rw [WP.block_append_iff]
  refine WP.mono (spread_ok hη (.inr ⟨rfl, rfl⟩) ct1 ⟨⟨σ.gpr .x1, 32 * dd η⟩, by rw [k1.rd, h.rd, hrd]; simp, by rw [k1.get .x1, h.x1]; exact hc _⟩) fun v ⟨k2, i2, b2⟩ => ?_
  have ct2 : Cts η v := ct1.keep fun r hr => k2.gpr r (fun h => by revert r; decide)
  have es : v.gpr .x2 = σ.gpr .x2 + BitVec.ofNat 64 (8 * g) := by rw [k2.get .x2, k1.get .x2, h.x2]
  refine WP.mono (tabEnd_ok hη fun o ho => ⟨⟨σ.gpr .x2, 1024⟩, by rw [k2.wr, k1.wr, h.wr, hwr]; simp, by
    have : o ≤ 768 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega_using [ho]
    rw [es, Offset.add_add]; exact Offset.contains_base _ (by omega_using [this, hg]) (by omega_using [this, hg])⟩) fun w ⟨k3, j2, j11⟩ => ?_
  have hm := k3.mem
  rw [k2.mem, k1.mem, es, ct2.x6] at hm
  have hpw : 2 ^ dd η ≤ 16 := by rcases hη with rfl | rfl <;> decide
  have b1' : ∀ k < 8, ((v.gpr .x7).extractLsb' (8 * k) 8).toNat = num σ.mem (vA σ 0 + BitVec.ofNat 64 (dd η * g)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η := fun k hk => by
    rw [k2.get .x7, b1 k hk, h.x0, hx _ d0]; rfl
  have b2' : ∀ k < 8, ((v.gpr .x8).extractLsb' (8 * k) 8).toNat = num σ.mem (vA σ 1 + BitVec.ofNat 64 (dd η * g)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η := fun k hk => by
    rw [b2 k hk, k1.mem, k1.get .x1, h.x1, hx _ d1]; rfl
  refine ⟨⟨?_, ?_, ?_, ct2.keep fun r hr => k3.gpr r (fun h => by revert r; decide), ?_, ?_, k3.rd.trans (k2.rd.trans (k1.rd.trans h.rd)),
    k3.wr.trans (k2.wr.trans (k1.wr.trans h.wr))⟩, by rw [j11, k2.get .x11, k1.get .x11]⟩
  · rw [k3.gpr _ (by decide), k2.get .x0, i1, h.x0, Offset.add_add, Nat.mul_succ]
  · rw [k3.gpr _ (by decide), i2, k1.get .x1, h.x1, Offset.add_add, Nat.mul_succ]
  · rw [j2, es, Offset.add_add, Nat.mul_succ]
  · rw [hm]
    refine h.out.next hη hg fun k hk => ?_
    rw [or_bytes (fun k hk => by rw [b1' k hk]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpw)
      (fun k hk => by rw [b2' k hk]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpw) hk, b1' k hk, b2' k hk]
  · rw [hm]; exact putT_frame η hg h.fr _ _

theorem cts_ok {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) : WP isa (.block (cts η)) s fun s' => Gp [.x3, .x4, .x5, .x6] s s' ∧ Cts η s' := by
  have c (s : State) (r : Reg) (v : BitVec 64) : WP isa (.block (Impl.Mont.AArch64.const64 r v)) s fun s' => Gp [r] s s' ∧ s'.gpr r = v :=
    WP.mono (Proof.Mont.AArch64.const64_run s r v) fun t e => by
      subst e
      exact ⟨⟨fun g hg => RegUpd.gpr_write_of_ne _ _ _ (fun e => hg (by simp [e])), rfl, rfl, rfl, rfl, rfl⟩, RegUpd.gpr_write_self _ _ _ _⟩
  have all (a b d e : BitVec 64) : WP isa (.block (Impl.Mont.AArch64.const64 .x3 a ++ Impl.Mont.AArch64.const64 .x4 b ++ Impl.Mont.AArch64.const64 .x5 d ++
      Impl.Mont.AArch64.const64 .x6 e)) s fun s' => Gp [.x3, .x4, .x5, .x6] s s' ∧ s'.gpr .x3 = a ∧ s'.gpr .x4 = b ∧ s'.gpr .x5 = d ∧ s'.gpr .x6 = e := by
    rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (c s .x3 a) fun s1 ⟨g1, h1⟩ => WP.mono (c s1 .x4 b) fun s2 ⟨g2, h2⟩ => WP.mono (c s2 .x5 d) fun s3 ⟨g3, h3⟩ =>
      WP.mono (c s3 .x6 e) fun s4 ⟨g4, h4⟩ => ⟨(((g1.trans g2).trans g3).trans g4).mono, ?_, ?_, ?_, h4⟩
    · rw [g4.get .x3, g3.get .x3, g2.get .x3, h1]
    · rw [g4.get .x4, g3.get .x4, h2]
    · rw [g4.get .x5, h3]
  rcases hη with rfl | rfl
  · exact WP.mono (all _ _ _ _) fun _ ⟨g, h⟩ => ⟨g, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · exact WP.mono (all _ _ _ _) fun _ ⟨g, h⟩ => ⟨g, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem movz11_ok (s : State) : WP isa (.block [.movz .x .x11 32 0]) s fun s' => Gp [.x11] s s' ∧ s'.gpr .x11 = BitVec.ofNat 64 32 := by
  arun
  gpd

theorem tbsInit_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} :
    WP isa (.block (cts η ++ ([.movz .x .x11 32 0] : List Instr))) s fun s' => Tbs η 0 s s' ∧ s'.gpr .x11 = BitVec.ofNat 64 32 := by
  rw [WP.block_append_iff]
  refine WP.mono (cts_ok hη s) fun u ⟨g1, h⟩ => WP.mono (movz11_ok u) fun w ⟨g2, h6⟩ => ?_
  have g := g1.trans g2
  exact ⟨⟨by rw [g.get .x0]; exact (BitVec.add_zero _).symm, by rw [g.get .x1]; exact (BitVec.add_zero _).symm, by rw [g.get .x2]; exact (BitVec.add_zero _).symm,
    h.keep fun r hr => g2.gpr r (fun h => by revert r; decide), ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,
    by rw [g.mem]; exact Frame.refl _ _, g.rd, g.wr⟩, h6⟩

theorem smallTable_correct {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) (hs : (stK η).pre s) :
    ∃ t s', Exec isa (smallTable η) s t s' ∧ abiPreserved s s' ∧ (stK η).post s s' := by
  have hW : WP isa (smallTable η) s (Tbs η 32 s) :=
    WP.seq (WP.mono (tbsInit_ok hη) fun u ⟨h, hc⟩ => wp_countdown (cnt := .x11) (by decide) (by decide) (fun i u => Tbs η i s u)
      (fun i hi u hu _ => tbs_ok hη hs hi hu) h hc)
  obtain ⟨t, s', he, h⟩ := hW
  exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of (by rcases hη with rfl | rfl <;> decide +kernel) (by rcases hη with rfl | rfl <;> decide +kernel) he
    (by rcases hη with rfl | rfl <;> decide +kernel), h.out.tab⟩

theorem smallTable_ct {η : Nat} (hη : η = 2 ∨ η = 4) : ConstantTime isa (stK η).pre (stK η).pub (smallTable η) := by
  have ag (s₁ s₂ : State) (_ : (stK η).pre s₁) (_ : (stK η).pre s₂) (hp : (stK η).pub s₁ s₂) :
      VG.AArch64.Taint.Agree (VG.AArch64.Taint.ofRegs [.x0, .x1, .x2]) s₁ s₂ :=
    Arith.agree_regs hp.2.2.2 fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2.1
  rcases hη with rfl | rfl
  · exact VG.Taint.constantTime (A := taint) (VG.AArch64.Taint.ofRegs [.x0, .x1, .x2]) ag (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (VG.AArch64.Taint.ofRegs [.x0, .x1, .x2]) ag (by taint_decide)

/-- A state that satisfies the preconditions. -/
def tsat (n : Nat) : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, n⟩, ⟨0x2000, n⟩]
  wr := [⟨0x3000, 1024⟩]

theorem smallTable_verified {η : Nat} (hη : η = 2 ∨ η = 4) : Verified AArch64.target (smallTable η) (Proof.MlDsa.pairTableContract η AArch64.abi) :=
  Verified.of_correct (smallTable_correct hη) (smallTable_ct hη) {
    pre := by sig_implies_pre [Proof.MlDsa.pairTableContract, Proof.MlDsa.pairTableSig, stK, AArch64.abi, AArch64.argRegs]
    post := by sig_implies_post [Proof.MlDsa.pairTableContract, Proof.MlDsa.pairTableSig, stK, AArch64.abi, AArch64.argRegs]
    pub := by sig_implies_pub [Proof.MlDsa.pairTableContract, Proof.MlDsa.pairTableSig, stK, AArch64.abi, AArch64.argRegs]
    sat := by
      refine ⟨tsat (32 * dd η), ?_⟩
      sig_pre [Proof.MlDsa.pairTableContract, Proof.MlDsa.pairTableSig, stK, AArch64.abi, AArch64.argRegs]
      rcases hη with rfl | rfl
      all_goals
        and_intros
        all_goals first
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | decide }
end VG.Proof.MlDsa.AArch64.Optimized.Small
