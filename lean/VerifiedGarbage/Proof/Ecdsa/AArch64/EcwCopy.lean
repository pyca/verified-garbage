module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralMul
public import VerifiedGarbage.Proof.Mont.AArch64.Words
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-!
# The window functions' copies by 16-byte pieces

`GeneralMul.qcopy` copies `x4 ≥ 1` pieces of 16 bytes from `x2` to `x1`
(`qcopy_ok`), through `v0`; `cp_ok` is it from three registers. What a copy
leaves is said byte by byte (`Cpd`), and nothing else in memory changes.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.Ecw

open VG VG.AArch64 VG.Impl.Ecdsa.Verify.AArch64.GeneralMul
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (read_x)

/-- The `L` bytes at offset `d` of `base` in `m` are those at offset `a` in `m₀`. -/
def Cpd (base : Addr) (d a L : Nat) (m₀ m : Mem) : Prop :=
  ∀ t < L, m (off base (d + t)) = m₀ (off base (a + t))

/-- The registers but `gs`, the vector registers but `ws`, the regions and `sp`. -/
structure EKeep (gs : List Reg) (ws : List VReg) (s t : State) : Prop where
  gpr : ∀ r, r ∉ gs → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  v : ∀ r, r ∉ ws → t.v r = s.v r

theorem EKeep.refl (gs : List Reg) (ws : List VReg) (s : State) : EKeep gs ws s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem EKeep.trans {gs : List Reg} {ws : List VReg} {s t u : State} (h : EKeep gs ws s t) (k : EKeep gs ws t u) :
    EKeep gs ws s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp,
    fun r hr => (k.v r hr).trans (h.v r hr)⟩

theorem EKeep.mono {gs gs' : List Reg} {ws ws' : List VReg} {s t : State} (h : EKeep gs ws s t)
    (hg : ∀ r ∈ gs, r ∈ gs') (hw : ∀ r ∈ ws, r ∈ ws') : EKeep gs' ws' s t :=
  ⟨fun r hr => h.gpr r fun h' => hr (hg r h'), h.rd, h.wr, h.sp, fun r hr => h.v r fun h' => hr (hw r h')⟩

theorem EKeep.scr {gs : List Reg} {ws : List VReg} {s t : State} {base : Addr} {sz : Nat} (h : EKeep gs ws s t)
    (hs : Scr s base sz) (h0 : Reg.x0 ∉ gs) : Scr t base sz :=
  ⟨by rw [h.gpr _ h0]; exact hs.x0, by rw [h.wr]; exact hs.wr, hs.nowrap, hs.enc⟩

/-- The distance from `off base e` to `x`, by `x`'s offset. -/
theorem sub_off_toNat (base x : Addr) {e : Nat} (he : e < 2 ^ 64) :
    (x - off base e).toNat = (ofs base x + (2 ^ 64 - e)) % 2 ^ 64 := by
  simp only [ofs, off]
  rw [show x - (base + BitVec.ofNat 64 e) = (x - base) - BitVec.ofNat 64 e by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]; omega]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he, Nat.add_comm]

/-- One more piece copied: the bytes `[d + 16 i, d + 16 i + 16)` from `[a + 16 i, …)`. -/
theorem cpd_step {base : Addr} {d a i sz : Nat} {m₀ m : Mem} (hn : base.toNat + sz ≤ 2 ^ 64) (hsz : sz ≤ 32768)
    (hd : d + 16 * (i + 1) ≤ sz) (ha : a + 16 * (i + 1) ≤ sz)
    (hsep : a + 16 * (i + 1) ≤ d ∨ d + 16 * (i + 1) ≤ a)
    (C : Cpd base d a (16 * i) m₀ m) (U : Unch base [(d, 16 * i)] m₀ m) :
    Cpd base d a (16 * (i + 1)) m₀ (m.write (off base (d + 16 * i)) 16 (m.read (off base (a + 16 * i)) 16)) ∧
      Unch base [(d, 16 * (i + 1))] m₀ (m.write (off base (d + 16 * i)) 16 (m.read (off base (a + 16 * i)) 16)) := by
  obtain ofo : ∀ e, e < sz → ofs base (off base e) = e := fun e he => by
    have := ofs_off base (d := e) (i := 0) (by omega_using [hn, he])
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] using this
  refine ⟨fun t ht => ?_, fun x hx => ?_⟩
  · by_cases h : t < 16 * i
    · rw [Mem.write_apply (by
        rw [sub_off_toNat _ _ (by omega_using [hn, hd]), ofo _ (by omega_using [hd, ht])]
        intro hlt; have : (d + t + (2 ^ 64 - (d + 16 * i))) % 2 ^ 64 < 16 := hlt
        omega_using [this, h, hd, hsz])]
      exact C t h
    · obtain ⟨u, rfl⟩ : ∃ u, t = 16 * i + u := ⟨t - 16 * i, by omega_using [h]⟩
      have hu : u < 16 := by omega_using [ht]
      simp only [Mem.write]
      rw [sub_off_toNat _ _ (by omega_using [hn, hd]), ofo _ (by omega_using [hd, ht])]
      have e : (d + (16 * i + u) + (2 ^ 64 - (d + 16 * i))) % 2 ^ 64 = u := by omega_using [hu, hd, hsz]
      rw [e]; simp only [hu, ↓reduceIte]; rw [Mem.extractLsb'_read _ _ hu, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        show a + 16 * i + u = a + (16 * i + u) by omega_using []]
      refine U _ fun w hw => ?_
      rw [List.mem_singleton.mp hw]
      rw [show base + BitVec.ofNat 64 (a + (16 * i + u)) = off base (a + (16 * i + u)) from rfl,
        ofo _ (by omega_using [ha, hu])]
      omega_using [hsep, hu]
  · have hx1 := hx _ (List.mem_singleton_self _)
    rw [Mem.write_apply (by
      rw [sub_off_toNat _ _ (by omega_using [hn, hd])]
      intro hlt; have : (ofs base x + (2 ^ 64 - (d + 16 * i))) % 2 ^ 64 < 16 := hlt
      have hlt' := (x - base).isLt
      simp only [ofs] at hx1 this
      omega_using [this, hx1, hd, hsz, hlt'])]
    exact U x fun w hw => by
      rw [List.mem_singleton.mp hw]
      dsimp only at hx1 ⊢
      omega_using [hx1]

/-- An iteration's invariant after `i` of `cnt` pieces. -/
structure QInv (base : Addr) (d a cnt : Nat) (s₀ : State) (i : Nat) (s : State) : Prop where
  le : i ≤ cnt
  x1 : s.gpr .x1 = off base (d + 16 * i)
  x2 : s.gpr .x2 = off base (a + 16 * i)
  x4 : s.gpr .x4 = BitVec.ofNat 64 (cnt - i)
  keep : EKeep [.x1, .x2, .x4] [.v0] s₀ s
  cpd : Cpd base d a (16 * i) s₀.mem s.mem
  unch : Unch base [(d, 16 * i)] s₀.mem s.mem

/-- `[x1 …] = [x2 …]`, `x4 = cnt ≥ 1` pieces, the ranges apart, in the working space. -/
theorem qcopy_ok {sz : Nat} {s : State} {base : Addr} (hs : Scr s base sz) {d a cnt : Nat}
    (h1 : s.gpr .x1 = off base d) (h2 : s.gpr .x2 = off base a) (h4 : s.gpr .x4 = BitVec.ofNat 64 cnt)
    (hc : 1 ≤ cnt) (hd : d + 16 * cnt ≤ sz) (ha : a + 16 * cnt ≤ sz)
    (hsep : a + 16 * cnt ≤ d ∨ d + 16 * cnt ≤ a) :
    WP isa qcopy s fun t => Cpd base d a (16 * cnt) s.mem t.mem ∧ Unch base [(d, 16 * cnt)] s.mem t.mem ∧
      EKeep [.x1, .x2, .x4] [.v0] s t ∧ t.gpr .x1 = off base (d + 16 * cnt) ∧
      t.gpr .x2 = off base (a + 16 * cnt) ∧ t.gpr .x4 = 0 := by
  have hn := hs.nowrap
  have henc := hs.enc
  refine countLoopR_ok (r := .x4) (n := cnt) (Inv := fun j t => QInv base d a cnt s (cnt - j) t)
    (by omega_using [henc, hd]) (fun j t hj1 hjn I => ?_) (fun t I => ?_) hc
    ⟨Nat.sub_le _ _, by rw [h1, Nat.sub_self, Nat.mul_zero, Nat.add_zero],
      by rw [h2, Nat.sub_self, Nat.mul_zero, Nat.add_zero], by rw [h4, Nat.sub_self, Nat.sub_zero],
      EKeep.refl _ _ _, fun t ht => absurd ht (by rw [Nat.sub_self]; omega_using []),
      fun x _ => rfl⟩
  · -- One piece: `i = cnt - j`.
    obtain ⟨hle, e1, e2, e4, K, C, U⟩ := I
    have hi : cnt - j < cnt := by omega_using [hj1, hjn]
    have hrd : InRegions (t.rd ++ t.wr) (t.gpr .x2 + BitVec.ofNat 64 0) 16 := by
      rw [e2, BitVec.add_zero, K.wr]
      exact ⟨_, List.mem_append_right _ hs.wr, hs.contains (by omega_using [ha, hi]) (by decide)⟩
    have hwr : ∀ u : State, u.wr = t.wr → u.gpr .x1 = t.gpr .x1 →
        InRegions u.wr (u.gpr .x1 + BitVec.ofNat 64 0) 16 := fun u hu hx => by
      rw [hx, e1, BitVec.add_zero, hu, K.wr]
      exact ⟨_, hs.wr, hs.contains (by omega_using [hd, hi]) (by decide)⟩
    refine wp_ldrq (by decide) hrd ?_
    rw [← List.singleton_append, WP.block_append_iff]
    refine wp_strq (by decide) (hwr _ rfl (congrFun (RegUpd.gpr_setV _ _ _) _)) ?_
    -- The counters.
    generalize hu : ({ (t.setV .v0 (t.mem.read (t.gpr .x2 + BitVec.ofNat 64 0) 16)) with
      mem := (t.setV .v0 (t.mem.read (t.gpr .x2 + BitVec.ofNat 64 0) 16)).mem.write
        ((t.setV .v0 (t.mem.read (t.gpr .x2 + BitVec.ofNat 64 0) 16)).gpr .x1 + BitVec.ofNat 64 0) 16
        ((t.setV .v0 (t.mem.read (t.gpr .x2 + BitVec.ofNat 64 0) 16)).v .v0) } : State) = u
    obtain um : u.mem = t.mem.write (off base (d + 16 * (cnt - j))) 16 (t.mem.read (off base (a + 16 * (cnt - j))) 16) := by
      rw [← hu]; simp only [RegUpd.gpr_setV, RegUpd.v_setV_self, RegUpd.mem_setV, e1, e2, BitVec.add_zero]
    obtain ug : ∀ r, u.gpr r = t.gpr r := fun r => by rw [← hu]; rfl
    obtain uv : ∀ r, r ≠ .v0 → u.v r = t.v r := fun r hr => by rw [← hu]; exact RegUpd.v_setV_of_ne _ _ hr
    obtain urd : u.rd = t.rd := by rw [← hu]; rfl
    obtain uwr : u.wr = t.wr := by rw [← hu]; rfl
    obtain usp : u.sp = t.sp := by rw [← hu]; rfl
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (16 : Nat) < 4096 by decide,
      show (1 : Nat) < 4096 by decide, ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq,
      BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    have hj : cnt - (j - 1) = cnt - j + 1 := by omega_using [hj1, hjn]
    refine ⟨⟨by omega_using [hj1, hjn], ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [RegUpd.gpr_write, ite_false, reduceCtorEq, ite_true]
      rw [ug, e1, hj, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        show d + 16 * (cnt - j + 1) = d + 16 * (cnt - j) + 16 by omega_using []]; exact BitVec.setWidth_eq _
    · simp only [RegUpd.gpr_write, ite_false, reduceCtorEq, ite_true]
      rw [ug, e2, hj, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        show a + 16 * (cnt - j + 1) = a + 16 * (cnt - j) + 16 by omega_using []]; exact BitVec.setWidth_eq _
    · simp only [RegUpd.gpr_write, ite_false, reduceCtorEq, ite_true]
      rw [ug, e4]; apply BitVec.eq_of_toNat_eq
      have hc16 : cnt < 2 ^ 16 := by omega_using [hd, henc]
      simp only [BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, Size.bits]
      omega_using [hc16, hj1, hjn]
    · refine K.trans ⟨fun r hr => ?_, urd, uwr, usp, fun r hr => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false, ug]
      · simp only [List.mem_singleton] at hr
        simp only [RegUpd.v_write]; exact uv r hr
    · simp only [RegUpd.mem_write]; rw [um, hj]
      exact (cpd_step hn henc (by omega_using [hd, hi]) (by omega_using [ha, hi]) (by omega_using [hsep, hi]) C U).1
    · simp only [RegUpd.mem_write]; rw [um, hj]
      exact (cpd_step hn henc (by omega_using [hd, hi]) (by omega_using [ha, hi]) (by omega_using [hsep, hi]) C U).2
    · rw [ug, e4]; apply BitVec.eq_of_toNat_eq
      have hc16 : cnt < 2 ^ 16 := by omega_using [hd, henc]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Size.bits]
      omega_using [hc16, hj1, hjn]
  · obtain ⟨hle, e1, e2, e4, K, C, U⟩ := I
    rw [Nat.sub_zero] at e1 e2 C U
    exact ⟨C, U, K, e1, e2, by rw [e4, Nat.sub_zero, Nat.sub_self]; rfl⟩

/-! ## The functions' addresses, from `x0 = base` and `x3 = n` -/

/-- The pieces of a point. -/
abbrev pcs (n : Nat) : Nat := (3 * n + 1) / 2

/-- The table's offset. -/
abbrev tbN (n : Nat) : Nat := (360 * n + 79) / 16 * 16

theorem slotA_ok {s : State} {base : Addr} {n : Nat} (h0 : s.gpr .x0 = base) (h3 : s.gpr .x3 = BitVec.ofNat 64 n)
    (hn : n ≤ 8) {d : Reg} {i : Nat} (hi : i < 64) (hd9 : d ≠ .x9) :
    WP isa (.block (slotA d i)) s fun t => t.gpr d = off base (64 + 8 * n * i) ∧ VKeep [d, .x9] [] s t := by
  apply WP.of_runBlock
  simp only [slotA, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (64 : Nat) < 4096 by decide,
    show 16 * 0 < Size.x.bits by decide, ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq,
    BitVec.setWidth_eq, Option.some.injEq, exists_eq_left', hd9]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h0, h3, off, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, Size.bits, Nat.mul_zero, Nat.shiftLeft_zero]
    have hp : n * (8 * i) ≤ 8 * 512 := Nat.mul_le_mul hn (by omega)
    have a1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    have a2 : 8 * i % 2 ^ 16 = 8 * i := Nat.mod_eq_of_lt (by omega)
    have a3 : 8 * i % 2 ^ 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
    have a4 : n * (8 * i) % 2 ^ 64 = n * (8 * i) := Nat.mod_eq_of_lt (by omega)
    simp only [a1, a2, a3, a4]
    rw [show 8 * n * i = n * (8 * i) by rw [Nat.mul_comm 8 n, Nat.mul_assoc]]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

theorem nqS_ok {s : State} {n : Nat} (h3 : s.gpr .x3 = BitVec.ofNat 64 n) (hn : n ≤ 8) :
    WP isa (.block nqS) s fun t => t.gpr .x10 = BitVec.ofNat 64 (pcs n) ∧
      t.gpr .x12 = BitVec.ofNat 64 (16 * pcs n) ∧ VKeep [.x10, .x12] [] s t := by
  apply WP.of_runBlock
  simp only [nqS, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (1 : Nat) < 4096 by decide,
    show 16 * 0 < Size.x.bits by decide, show (1 : Nat) < Size.x.bits by decide, show (4 : Nat) < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_setWidth, Size.bits, Nat.mul_zero, Nat.shiftLeft_zero, Nat.shiftRight_eq_div_pow, Nat.reducePow, BitVec.reduceToNat, Nat.reduceMod, pcs]
    omega
  · rw [h3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_setWidth, Size.bits, Nat.mul_zero, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.reducePow, BitVec.reduceToNat, Nat.reduceMod, Nat.reduceMul, pcs]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

theorem tbA_ok {s : State} {base : Addr} {n : Nat} (h0 : s.gpr .x0 = base) (h3 : s.gpr .x3 = BitVec.ofNat 64 n)
    (hn : n ≤ 8) :
    WP isa (.block tbA) s fun t => t.gpr .x13 = off base (tbN n) ∧ VKeep [.x13] [] s t := by
  apply WP.of_runBlock
  simp only [tbA, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (79 : Nat) < 4096 by decide,
    show 16 * 0 < Size.x.bits by decide, show (4 : Nat) < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h0, h3, off]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_setWidth, Size.bits, Nat.mul_zero, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.reducePow, BitVec.reduceToNat, Nat.reduceMod, Nat.reduceMul, tbN]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

/-- `cnt` pieces from the address in `src` to that in `dst`, through `x1`, `x2`, `x4`. -/
theorem cp_ok {sz : Nat} {s : State} {base : Addr} (hs : Scr s base sz) {dst src cr : Reg} {d a cnt : Nat}
    (hdst : s.gpr dst = off base d) (hsrc : s.gpr src = off base a) (hcr : s.gpr cr = BitVec.ofNat 64 cnt)
    (h1 : src ≠ .x1) (h4a : cr ≠ .x1) (h4b : cr ≠ .x2)
    (hc : 1 ≤ cnt) (hd : d + 16 * cnt ≤ sz) (ha : a + 16 * cnt ≤ sz)
    (hsep : a + 16 * cnt ≤ d ∨ d + 16 * cnt ≤ a) :
    WP isa (cp dst src cr) s fun t => Cpd base d a (16 * cnt) s.mem t.mem ∧ Unch base [(d, 16 * cnt)] s.mem t.mem ∧
      EKeep [.x1, .x2, .x4] [.v0] s t := by
  refine WP.seq ?_
  have W : WP isa (.block [.addImm .x .x1 dst 0, .addImm .x .x2 src 0, .addImm .x .x4 cr 0]) s fun t =>
      t.gpr .x1 = off base d ∧ t.gpr .x2 = off base a ∧ t.gpr .x4 = BitVec.ofNat 64 cnt ∧
      VKeep [.x1, .x2, .x4] [] s t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (0 : Nat) < 4096 by decide,
      ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, BitVec.add_zero,
      Option.some.injEq, exists_eq_left', h1, h4a, h4b]
    refine ⟨hdst, hsrc, hcr, fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]
  refine WP.mono W fun t ⟨e1, e2, e4, k⟩ => ?_
  have ht : Scr t base sz := ⟨by rw [k.gpr _ (by decide)]; exact hs.x0, by rw [k.wr]; exact hs.wr, hs.nowrap, hs.enc⟩
  refine WP.mono (qcopy_ok ht e1 e2 e4 hc hd ha hsep) fun u ⟨C, U, K, _, _, _⟩ => ?_
  refine ⟨by rw [← k.mem]; exact C, by rw [← k.mem]; exact U, ?_⟩
  exact (⟨fun r hr => k.gpr r hr, k.rd, k.wr, k.sp, fun r _ => k.v r List.not_mem_nil⟩ : EKeep [.x1, .x2, .x4] [.v0] s t).trans K

/-- Copied bytes give copied words. -/
theorem Cpd.word {base : Addr} {d a L : Nat} {m₀ m : Mem} (h : Cpd base d a L m₀ m) {k : Nat} (hk : 8 * k + 8 ≤ L) : word m base (d + 8 * k) = word m₀ base (a + 8 * k) := by
  show (m.read (off base (d + 8 * k)) (64 / 8)).setWidth 64 = (m₀.read (off base (a + 8 * k)) (64 / 8)).setWidth 64
  congr 1
  refine Mem.read_eq_of_bytes fun i hi => ?_
  rw [Mem.extractLsb'_read _ _ hi]
  have := h (8 * k + i) (by omega_using [hk, hi])
  rw [off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
    show d + 8 * k + i = d + (8 * k + i) by omega_using [], show a + 8 * k + i = a + (8 * k + i) by omega_using []]
  exact this

/-- Copied bytes give a copied number of `w` words at word `k`. -/
theorem Cpd.wordsVal {base : Addr} {d a L : Nat} {m₀ m : Mem} (h : Cpd base d a L m₀ m) {k w : Nat}
    (hk : 8 * k + 8 * w ≤ L) :
    wordsVal m base (d + 8 * k) w = wordsVal m₀ base (a + 8 * k) w := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
    simp only [VG.Proof.Mont.wordsVal]
    rw [h.word (by omega_using [hk]), show d + 8 * k + 8 = d + 8 * (k + 1) by omega_using [],
      show a + 8 * k + 8 = a + 8 * (k + 1) by omega_using [], ih (by omega_using [hk])]

end VG.Proof.Ecdsa.AArch64.Ecw
