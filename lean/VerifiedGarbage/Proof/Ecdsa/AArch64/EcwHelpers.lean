module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralMul
public import VerifiedGarbage.Proof.Mont.AArch64.Words
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec

-- separate module: the helpers' proofs need nothing of the curve function's, whose proof
-- (`GeneralMul.lean`) is what changes with the window's loop, so that it rebuilds without them

/-!
# The window functions' bodies

`GeneralMul.qcopy` copies `x4 ≥ 1` pieces of 16 bytes from `x2` to `x1`
(`qcopy_ok`), through `v0`; `cp_ok` is it from three registers. What a copy
leaves is said byte by byte (`Cpd`), and nothing else in memory changes.

`vg_ecw_dbl` (`dblB_ok`: `T = R`), `vg_ecw_set_o` (`setOB_ok`: `R` = entry 0),
`vg_ecw_store` (`storeB_ok`: entry `16 - x19` = `R`), `vg_ecw_init` and
`vg_ecw_select`, each from `x0 = base` and `x3 = n`: what they leave, byte by
byte, at the slots (`64 + 8 n i`) and the table (`tbN n`, an entry every
`16 (pcs n)` bytes); their calls (`hDbl_ok`, …) by `WP.callLeaf`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.Ecw

open VG VG.AArch64 VG.Impl.Ecdsa.Verify.AArch64.GeneralMul VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (read_x)
open VG.AArch64 (CallLink.Leaf)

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
abbrev tbN (_n : Nat) : Nat := 4096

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

theorem tbA_ok {s : State} {base : Addr} {n : Nat} (h0 : s.gpr .x0 = base) (_h3 : s.gpr .x3 = BitVec.ofNat 64 n)
    (_hn : n ≤ 8) :
    WP isa (.block tbA) s fun t => t.gpr .x13 = off base (tbN n) ∧ VKeep [.x13] [] s t := by
  apply WP.of_runBlock
  simp only [tbA, runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    show 16 * 0 < Size.x.bits by decide, ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h0, off]; rfl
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

/-- The working space's size. -/
abbrev wsz : Nat := 8192

/-- `n` words, `n` one of the curves'. -/
abbrev NOk (n : Nat) : Prop := n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8

theorem NOk.le {n : Nat} (h : NOk n) : n ≤ 8 := by rcases h with h | h | h | h <;> omega
theorem NOk.pos {n : Nat} (h : NOk n) : 1 ≤ n := by rcases h with h | h | h | h <;> omega

/-- The registers the functions change. -/
abbrev hClob : List Reg := [.x1, .x2, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

theorem keep_of_vkeep {gs : List Reg} {s t : State} (k : VKeep gs [] s t) (hg : ∀ r ∈ gs, r ∈ hClob) :
    EKeep hClob [.v0] s t :=
  ⟨fun r hr => k.gpr r fun h => hr (hg r h), k.rd, k.wr, k.sp, fun r _ => k.v r List.not_mem_nil⟩

/-- `T = R`: `16 (pcs n)` bytes from `RX`'s slot to `TX`'s. -/
theorem dblB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa dblB s fun t => Cpd base (64 + 8 * n * TX) (64 + 8 * n * RX) (16 * pcs n) s.mem t.mem ∧
      Unch base [(64 + 8 * n * TX, 16 * pcs n)] s.mem t.mem ∧ EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  rw [dblB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, _, k₁⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₁.gpr _ (by decide)]; exact hs.x0) (by rw [k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x5) (i := TX) (by decide) (by decide)) fun s₂ ⟨e5, k₂⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x6) (i := RX) (by decide) (by decide)) fun s₃ ⟨e6, k₃⟩ => ?_
  have m₃ : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem, k₁.mem]
  have K₃ : EKeep hClob [.v0] s s₃ :=
    ((keep_of_vkeep k₁ (by decide)).trans (keep_of_vkeep k₂ (by decide))).trans (keep_of_vkeep k₃ (by decide))
  have hs₃ : Scr s₃ base wsz := K₃.scr hs (by decide)
  refine WP.mono (cp_ok hs₃ (d := 64 + 8 * n * TX) (a := 64 + 8 * n * RX) (cnt := pcs n)
    (by rw [k₃.gpr _ (by decide)]; exact e5) e6
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10)
    (by decide) (by decide) (by decide) (by simp only [pcs]; omega)
    (by simp only [pcs, TX, wsz]; omega) (by simp only [pcs, RX, wsz]; omega)
    (by simp only [pcs, TX, RX]; omega)) fun t ⟨C, U, K⟩ => ?_
  rw [m₃] at C U
  exact ⟨C, U, K₃.trans (K.mono (by decide) (fun _ h => h))⟩

/-- `R` = entry 0: `16 (pcs n)` bytes from the table to `RX`'s slot. -/
theorem setOB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa setOB s fun t => Cpd base (64 + 8 * n * RX) (tbN n) (16 * pcs n) s.mem t.mem ∧
      Unch base [(64 + 8 * n * RX, 16 * pcs n)] s.mem t.mem ∧ EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  rw [setOB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, _, k₁⟩ => ?_
  refine WP.mono (tbA_ok (base := base) (by rw [k₁.gpr _ (by decide)]; exact hs.x0) (by rw [k₁.gpr _ (by decide)]; exact h3) h8)
    fun s₂ ⟨e13, k₂⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x6) (i := RX) (by decide) (by decide)) fun s₃ ⟨e6, k₃⟩ => ?_
  have m₃ : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem, k₁.mem]
  have K₃ : EKeep hClob [.v0] s s₃ :=
    ((keep_of_vkeep k₁ (by decide)).trans (keep_of_vkeep k₂ (by decide))).trans (keep_of_vkeep k₃ (by decide))
  have hs₃ : Scr s₃ base wsz := K₃.scr hs (by decide)
  refine WP.mono (cp_ok hs₃ (d := 64 + 8 * n * RX) (a := tbN n) (cnt := pcs n)
    e6 (by rw [k₃.gpr _ (by decide)]; exact e13)
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10)
    (by decide) (by decide) (by decide) (by simp only [pcs]; omega)
    (by simp only [pcs, RX, wsz]; omega) (by simp only [pcs, tbN, wsz]; omega)
    (by simp only [pcs, tbN, RX]; omega)) fun t ⟨C, U, K⟩ => ?_
  rw [m₃] at C U
  exact ⟨C, U, K₃.trans (K.mono (by decide) (fun _ h => h))⟩

/-- The table's entry `m`. -/
abbrev ent (n m : Nat) : Nat := tbN n + 16 * pcs n * m

/-- `x5 = 16 - j`, times the stride, added to the table's address. -/
theorem storeIdx_ok {s : State} {base : Addr} {n j : Nat} (hn : n ≤ 8) (hj : j ≤ 16)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) (h12 : s.gpr .x12 = BitVec.ofNat 64 (16 * pcs n))
    (h13 : s.gpr .x13 = off base (tbN n)) :
    WP isa (.block [.movz .x .x5 16 0, .sub .x .x5 .x5 .x19, .mul .x .x5 .x5 .x12, .add .x .x13 .x13 .x5]) s
      fun t => t.gpr .x13 = off base (ent n (16 - j)) ∧ VKeep [.x5, .x13] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show 16 * 0 < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h19, h12, h13, off, off, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hp : pcs n ≤ 12 := by simp only [pcs]; omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, Size.bits, Nat.mul_zero, Nat.shiftLeft_zero, ent, tbN]
    have e1 : (2 ^ 64 - j % 2 ^ 64 + BitVec.toNat (16 : BitVec 16) % 2 ^ 64 % 2 ^ 64) % 2 ^ 64 = 16 - j := by
      rw [show BitVec.toNat (16 : BitVec 16) = 16 from rfl]; omega
    have a2 : 16 * pcs n % 2 ^ 64 = 16 * pcs n := Nat.mod_eq_of_lt (by omega)
    have hprod : (16 - j) * (16 * pcs n) < 2 ^ 64 := by
      have : (16 - j) * (16 * pcs n) ≤ 16 * (16 * 12) := Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [e1, a2, Nat.mod_eq_of_lt hprod, Nat.mul_comm (16 - j)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- Entry `16 - j` = `R`, for `x19 = j`, `2 ≤ j ≤ 14`. -/
theorem storeB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 16) (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa storeB s fun t => Cpd base (ent n (16 - j)) (64 + 8 * n * RX) (16 * pcs n) s.mem t.mem ∧
      Unch base [(ent n (16 - j), 16 * pcs n)] s.mem t.mem ∧ EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  rw [storeB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, e12, k₁⟩ => ?_
  refine WP.mono (tbA_ok (base := base) (by rw [k₁.gpr _ (by decide)]; exact hs.x0) (by rw [k₁.gpr _ (by decide)]; exact h3) h8)
    fun s₂ ⟨e13, k₂⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x6) (i := RX) (by decide) (by decide)) fun s₃ ⟨e6, k₃⟩ => ?_
  refine WP.mono (storeIdx_ok (base := base) h8 hj
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h19)
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e12)
    (by rw [k₃.gpr _ (by decide)]; exact e13)) fun s₄ ⟨e13', k₄⟩ => ?_
  have m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  have K₄ : EKeep hClob [.v0] s s₄ :=
    (((keep_of_vkeep k₁ (by decide)).trans (keep_of_vkeep k₂ (by decide))).trans
      (keep_of_vkeep k₃ (by decide))).trans (keep_of_vkeep k₄ (by decide))
  have hs₄ : Scr s₄ base wsz := K₄.scr hs (by decide)
  have hp : pcs n ≤ 12 := by simp only [pcs]; omega
  refine WP.mono (cp_ok hs₄ (d := ent n (16 - j)) (a := 64 + 8 * n * RX) (cnt := pcs n)
    e13' (by rw [k₄.gpr _ (by decide)]; exact e6)
    (by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10)
    (by decide) (by decide) (by decide) (by simp only [pcs]; omega)
    (by
      have : 16 * pcs n * (16 - j) ≤ 16 * pcs n * 15 := Nat.mul_le_mul_left _ (by omega)
      simp only [ent, tbN, wsz] at this ⊢; omega)
    (by simp only [pcs, RX, wsz]; omega)
    (by simp only [ent, pcs, tbN, RX]; omega)) fun t ⟨C, U, K⟩ => ?_
  rw [m₄] at C U
  exact ⟨C, U, K₄.trans (K.mono (by decide) (fun _ h => h))⟩

/-- A copy of `cnt` pieces, at word level: `w ≤ 2 cnt` words copied, and the
words of a range apart from the destination kept. -/
theorem cpd_wv {base : Addr} {d a cnt : Nat} {m₀ m : Mem} (C : Cpd base d a (16 * cnt) m₀ m)
    {k w : Nat} (hk : 8 * k + 8 * w ≤ 16 * cnt) :
    VG.Proof.Mont.wordsVal m base (d + 8 * k) w = VG.Proof.Mont.wordsVal m₀ base (a + 8 * k) w :=
  C.wordsVal hk

theorem unch1_wv {base : Addr} {d L : Nat} {m₀ m : Mem} (U : Unch base [(d, L)] m₀ m) {o w : Nat}
    (ho : o + 8 * w ≤ d ∨ d + L ≤ o) (hw : o + 8 * w ≤ 2 ^ 64) :
    VG.Proof.Mont.wordsVal m base o w = VG.Proof.Mont.wordsVal m₀ base o w :=
  U.wordsVal (fun x hx => by rw [List.mem_singleton.mp hx]; exact ho) hw

/-- The registers of `init`'s first block. -/
theorem initA_ok {s : State} {n : Nat} (h3 : s.gpr .x3 = BitVec.ofNat 64 n) (hn : n ≤ 8) :
    WP isa (.block [.addImm .x .x11 .x3 1, .lsr .x .x11 .x11 1, .lsl .x .x14 .x3 3]) s fun t =>
      t.gpr .x11 = BitVec.ofNat 64 ((n + 1) / 2) ∧ t.gpr .x14 = BitVec.ofNat 64 (8 * n) ∧
      VKeep [.x11, .x14] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (1 : Nat) < 4096 by decide,
    show (1 : Nat) < Size.x.bits by decide, show (3 : Nat) < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Size.bits,
      Nat.shiftRight_eq_div_pow]
    omega
  · rw [h3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Size.bits, Nat.shiftLeft_eq]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- `x15 = x13 + x14`, `x16 = x15 + x14`. -/
theorem initB2_ok {s : State} {base : Addr} {e n : Nat} (h13 : s.gpr .x13 = off base e)
    (h14 : s.gpr .x14 = BitVec.ofNat 64 (8 * n)) :
    WP isa (.block [.add .x .x15 .x13 .x14, .add .x .x16 .x15 .x14]) s fun t =>
      t.gpr .x15 = off base (e + 8 * n) ∧ t.gpr .x16 = off base (e + 16 * n) ∧ VKeep [.x15, .x16] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h13, h14, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [h13, h14, off, off, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
      show e + (8 * n + 8 * n) = e + 16 * n by omega]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- The three pointers to the next entry. -/
theorem initB3_ok {s : State} {base : Addr} {e n q : Nat} (h13 : s.gpr .x13 = off base e)
    (h15 : s.gpr .x15 = off base (e + 8 * n)) (h16 : s.gpr .x16 = off base (e + 16 * n))
    (h12 : s.gpr .x12 = BitVec.ofNat 64 q) :
    WP isa (.block [.add .x .x13 .x13 .x12, .add .x .x15 .x15 .x12, .add .x .x16 .x16 .x12]) s fun t =>
      t.gpr .x13 = off base (e + q) ∧ t.gpr .x15 = off base (e + q + 8 * n) ∧
      t.gpr .x16 = off base (e + q + 16 * n) ∧ VKeep [.x13, .x15, .x16] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h13, h12, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [h15, h12, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show e + 8 * n + q = e + q + 8 * n by omega]
  · rw [h16, h12, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show e + 16 * n + q = e + q + 16 * n by omega]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- Slot `i`'s offset. -/
abbrev so (n i : Nat) : Nat := 64 + 8 * n * i

/-- `init`: entry 0 = `(ZERO : ONEP : ZERO)`, entry 1 = `(RX : RY : ONEP)`, and
`T = R = (RX : RY : ONEP)`. -/
theorem initB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa initB s fun t =>
      VG.Proof.Mont.wordsVal t.mem base (ent n 0) n = VG.Proof.Mont.wordsVal s.mem base (so n ZERO) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 0 + 8 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 0 + 16 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ZERO) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 1) n = VG.Proof.Mont.wordsVal s.mem base (so n RX) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 1 + 8 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n RY) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 1 + 16 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n TX) n = VG.Proof.Mont.wordsVal s.mem base (so n RX) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n TY) n = VG.Proof.Mont.wordsVal s.mem base (so n RY) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n TZ) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n RX) n = VG.Proof.Mont.wordsVal s.mem base (so n RX) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n RY) n = VG.Proof.Mont.wordsVal s.mem base (so n RY) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n RZ) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n ∧
      Unch base [(ent n 0, 32 * pcs n), (so n TX, 16 * pcs n), (so n RX, 16 * pcs n)] s.mem t.mem ∧
      EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  have hnn : base.toNat + wsz ≤ 2 ^ 64 := hs.nowrap
  have hp : pcs n ≤ 12 := by simp only [pcs]; omega
  have hent0 : ent n 0 = tbN n := by simp only [ent, Nat.mul_zero, Nat.add_zero]
  rw [initB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff,
    WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, e12, k₁⟩ => ?_
  have K₁ : EKeep hClob [.v0] s s₁ := keep_of_vkeep k₁ (by decide)
  refine WP.mono (tbA_ok (base := base) (by rw [K₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₁.gpr _ (by decide)]; exact h3) h8) fun s₂ ⟨e13, k₂⟩ => ?_
  have K₂ : EKeep hClob [.v0] s s₂ := K₁.trans (keep_of_vkeep k₂ (by decide))
  refine WP.mono (initA_ok (by rw [K₂.gpr _ (by decide)]; exact h3) h8) fun s₃ ⟨e11, e14, k₃⟩ => ?_
  have K₃ : EKeep hClob [.v0] s s₃ := K₂.trans (keep_of_vkeep k₃ (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x5) (i := ZERO) (by rw [K₃.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₃.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun s₄ ⟨e5, k₄⟩ => ?_
  have K₄ : EKeep hClob [.v0] s s₄ := K₃.trans (keep_of_vkeep k₄ (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x6) (i := ONEP) (by rw [K₄.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₄.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun s₅ ⟨e6, k₅⟩ => ?_
  have K₅ : EKeep hClob [.v0] s s₅ := K₄.trans (keep_of_vkeep k₅ (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x7) (i := RX) (by rw [K₅.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₅.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun s₆ ⟨e7, k₆⟩ => ?_
  have K₆ : EKeep hClob [.v0] s s₆ := K₅.trans (keep_of_vkeep k₆ (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x8) (i := RY) (by rw [K₆.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₆.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun s₇ ⟨e8, k₇⟩ => ?_
  have K₇ : EKeep hClob [.v0] s s₇ := K₆.trans (keep_of_vkeep k₇ (by decide))
  refine WP.mono (initB2_ok (base := base) (e := ent n 0) (n := n)
    (by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide), k₄.gpr _ (by decide),
      k₃.gpr _ (by decide), hent0]; exact e13)
    (by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide), k₄.gpr _ (by decide)]; exact e14))
    fun s₈ ⟨e15, e16, k₈⟩ => ?_
  have K₈ : EKeep hClob [.v0] s s₈ := K₇.trans (keep_of_vkeep k₈ (by decide))
  have m₈ : s₈.mem = s.mem := by rw [k₈.mem, k₇.mem, k₆.mem, k₅.mem, k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  -- The register values from here on (`cp` changes only `x1`, `x2`, `x4`, `v0`).
  have hs₈ : Scr s₈ base wsz := K₈.scr hs (by decide)
  have g : ∀ {u : State}, EKeep [.x1, .x2, .x4] [.v0] s₈ u → ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → u.gpr r = s₈.gpr r :=
    fun k r h1 h2 h4 => k.gpr r (by simp [h1, h2, h4])
  have r13 : s₈.gpr .x13 = off base (ent n 0) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide),
      k₄.gpr _ (by decide), k₃.gpr _ (by decide), hent0]; exact e13
  have r11 : s₈.gpr .x11 = BitVec.ofNat 64 ((n + 1) / 2) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide),
      k₄.gpr _ (by decide)]; exact e11
  have r10 : s₈.gpr .x10 = BitVec.ofNat 64 (pcs n) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide),
      k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10
  have r12 : s₈.gpr .x12 = BitVec.ofNat 64 (16 * pcs n) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide),
      k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e12
  have r5 : s₈.gpr .x5 = off base (so n ZERO) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide)]; exact e5
  have r6 : s₈.gpr .x6 = off base (so n ONEP) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide)]; exact e6
  have r7 : s₈.gpr .x7 = off base (so n RX) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide)]; exact e7
  have r8 : s₈.gpr .x8 = off base (so n RY) := by rw [k₈.gpr _ (by decide)]; exact e8
  have hh : 1 ≤ (n + 1) / 2 := by omega
  have hP : 16 * pcs n = 16 * ((n + 1) / 2) + 16 * n := by simp only [pcs]; omega
  -- 1: entry 0's `X` = ZERO.
  refine WP.seq (WP.mono (cp_ok hs₈ (d := ent n 0) (a := so n ZERO) (cnt := (n + 1) / 2) r13 r5 r11
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, ZERO, wsz]; omega)
    (by simp only [ent, tbN, so, ZERO]; omega)) fun u₁ ⟨C₁, U₁, k₁'⟩ => ?_)
  have hu₁ : Scr u₁ base wsz := k₁'.scr hs₈ (by decide)
  -- 2: entry 0's `Y` = ONEP.
  refine WP.seq (WP.mono (cp_ok hu₁ (d := ent n 0 + 8 * n) (a := so n ONEP) (cnt := (n + 1) / 2)
    (by rw [g k₁' _ (by decide) (by decide) (by decide)]; exact e15)
    (by rw [g k₁' _ (by decide) (by decide) (by decide)]; exact r6)
    (by rw [g k₁' _ (by decide) (by decide) (by decide)]; exact r11)
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, ONEP, wsz]; omega)
    (by simp only [ent, tbN, so, ONEP]; omega)) fun u₂ ⟨C₂, U₂, k₂'⟩ => ?_)
  have hu₂ : Scr u₂ base wsz := k₂'.scr hu₁ (by decide)
  have k₁₂ : EKeep [.x1, .x2, .x4] [.v0] s₈ u₂ := k₁'.trans k₂'
  -- 3: entry 0's `Z` = ZERO.
  refine WP.seq (WP.mono (cp_ok hu₂ (d := ent n 0 + 16 * n) (a := so n ZERO) (cnt := (n + 1) / 2)
    (by rw [g k₁₂ _ (by decide) (by decide) (by decide)]; exact e16)
    (by rw [g k₁₂ _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [g k₁₂ _ (by decide) (by decide) (by decide)]; exact r11)
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, ZERO, wsz]; omega)
    (by simp only [ent, tbN, so, ZERO]; omega)) fun u₃ ⟨C₃, U₃, k₃'⟩ => ?_)
  have hu₃ : Scr u₃ base wsz := k₃'.scr hu₂ (by decide)
  have k₁₃ : EKeep [.x1, .x2, .x4] [.v0] s₈ u₃ := k₁₂.trans k₃'
  -- The next entry.
  refine WP.seq (WP.mono (initB3_ok (base := base) (e := ent n 0) (n := n) (q := 16 * pcs n)
    (by rw [g k₁₃ _ (by decide) (by decide) (by decide)]; exact r13)
    (by rw [g k₁₃ _ (by decide) (by decide) (by decide)]; exact e15)
    (by rw [g k₁₃ _ (by decide) (by decide) (by decide)]; exact e16)
    (by rw [g k₁₃ _ (by decide) (by decide) (by decide)]; exact r12)) fun v₁ ⟨f13, f15, f16, j₁⟩ => ?_)
  have hv₁ : Scr v₁ base wsz := ⟨by rw [j₁.gpr _ (by decide)]; exact hu₃.x0, by rw [j₁.wr]; exact hu₃.wr, hu₃.nowrap, hu₃.enc⟩
  have e01 : ent n 0 + 16 * pcs n = ent n 1 := by simp only [ent]; omega
  rw [e01] at f13 f15 f16
  have gv : ∀ r, r ≠ .x13 → r ≠ .x15 → r ≠ .x16 → v₁.gpr r = u₃.gpr r := fun r a b c =>
    j₁.gpr r (by simp [a, b, c])
  -- 4: entry 1's `X` = RX.
  refine WP.seq (WP.mono (cp_ok hv₁ (d := ent n 1) (a := so n RX) (cnt := (n + 1) / 2) f13
    (by rw [gv _ (by decide) (by decide) (by decide), g k₁₃ _ (by decide) (by decide) (by decide)]; exact r7)
    (by rw [gv _ (by decide) (by decide) (by decide), g k₁₃ _ (by decide) (by decide) (by decide)]; exact r11)
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, RX, wsz]; omega)
    (by simp only [ent, tbN, so, RX]; omega)) fun u₄ ⟨C₄, U₄, k₄'⟩ => ?_)
  have hu₄ : Scr u₄ base wsz := k₄'.scr hv₁ (by decide)
  have gw : ∀ {u : State}, EKeep [.x1, .x2, .x4] [.v0] v₁ u → ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → u.gpr r = v₁.gpr r :=
    fun k r h1 h2 h4 => k.gpr r (by simp [h1, h2, h4])
  have r11' : v₁.gpr .x11 = BitVec.ofNat 64 ((n + 1) / 2) := by
    rw [gv _ (by decide) (by decide) (by decide), g k₁₃ _ (by decide) (by decide) (by decide)]; exact r11
  -- 5: entry 1's `Y` = RY.
  refine WP.seq (WP.mono (cp_ok hu₄ (d := ent n 1 + 8 * n) (a := so n RY) (cnt := (n + 1) / 2)
    (by rw [gw k₄' _ (by decide) (by decide) (by decide)]; exact f15)
    (by rw [gw k₄' _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide)]; exact r8)
    (by rw [gw k₄' _ (by decide) (by decide) (by decide)]; exact r11')
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, RY, wsz]; omega)
    (by simp only [ent, tbN, so, RY]; omega)) fun u₅ ⟨C₅, U₅, k₅'⟩ => ?_)
  have hu₅ : Scr u₅ base wsz := k₅'.scr hu₄ (by decide)
  have k₄₅ : EKeep [.x1, .x2, .x4] [.v0] v₁ u₅ := k₄'.trans k₅'
  -- 6: entry 1's `Z` = ONEP.
  refine WP.seq (WP.mono (cp_ok hu₅ (d := ent n 1 + 16 * n) (a := so n ONEP) (cnt := (n + 1) / 2)
    (by rw [gw k₄₅ _ (by decide) (by decide) (by decide)]; exact f16)
    (by rw [gw k₄₅ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide)]; exact r6)
    (by rw [gw k₄₅ _ (by decide) (by decide) (by decide)]; exact r11')
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, ONEP, wsz]; omega)
    (by simp only [ent, tbN, so, ONEP]; omega)) fun u₆ ⟨C₆, U₆, k₆'⟩ => ?_)
  have hu₆ : Scr u₆ base wsz := k₆'.scr hu₅ (by decide)
  have k₄₆ : EKeep [.x1, .x2, .x4] [.v0] v₁ u₆ := k₄₅.trans k₆'
  -- `x5 = TX`, `x6 = RX`.
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (slotA_ok (base := base) (d := .x5) (i := TX)
    (by rw [gw k₄₆ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide)]; exact hs₈.x0)
    (by rw [gw k₄₆ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide), k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide),
      k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun w₁ ⟨x5', l₁⟩ => ?_
  refine WP.mono (slotA_ok (base := base) (d := .x6) (i := RX)
    (by rw [l₁.gpr _ (by decide), gw k₄₆ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide)]; exact hs₈.x0)
    (by rw [l₁.gpr _ (by decide), gw k₄₆ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide), k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide),
      k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun w₂ ⟨x6', l₂⟩ => ?_
  have hw₂ : Scr w₂ base wsz :=
    ⟨by rw [l₂.gpr _ (by decide), l₁.gpr _ (by decide)]; exact hu₆.x0, by rw [l₂.wr, l₁.wr]; exact hu₆.wr, hu₆.nowrap, hu₆.enc⟩
  have mw : w₂.mem = u₆.mem := by rw [l₂.mem, l₁.mem]
  have x13w : w₂.gpr .x13 = off base (ent n 1) := by
    rw [l₂.gpr _ (by decide), l₁.gpr _ (by decide), gw k₄₆ _ (by decide) (by decide) (by decide)]; exact f13
  have x10w : w₂.gpr .x10 = BitVec.ofNat 64 (pcs n) := by
    rw [l₂.gpr _ (by decide), l₁.gpr _ (by decide), gw k₄₆ _ (by decide) (by decide) (by decide),
      gv _ (by decide) (by decide) (by decide), g k₁₃ _ (by decide) (by decide) (by decide)]; exact r10
  -- 7: `T` = entry 1.
  refine WP.seq (WP.mono (cp_ok hw₂ (d := so n TX) (a := ent n 1) (cnt := pcs n)
    (by rw [l₂.gpr _ (by decide)]; exact x5') x13w x10w
    (by decide) (by decide) (by decide) (by omega) (by simp only [so, TX, wsz]; omega) (by simp only [ent, tbN, wsz]; omega)
    (by simp only [ent, tbN, so, TX]; omega)) fun u₇ ⟨C₇, U₇, k₇'⟩ => ?_)
  have hu₇ : Scr u₇ base wsz := k₇'.scr hw₂ (by decide)
  -- 8: `R` = entry 1.
  refine WP.mono (cp_ok hu₇ (d := so n RX) (a := ent n 1) (cnt := pcs n)
    (by rw [k₇'.gpr _ (by decide)]; exact x6') (by rw [k₇'.gpr _ (by decide)]; exact x13w)
    (by rw [k₇'.gpr _ (by decide)]; exact x10w)
    (by decide) (by decide) (by decide) (by omega) (by simp only [so, RX, wsz]; omega) (by simp only [ent, tbN, wsz]; omega)
    (by simp only [ent, tbN, so, RX]; omega)) fun t ⟨C₈, U₈, k₈'⟩ => ?_
  -- The words.
  rw [mw] at C₇ U₇
  have mv : v₁.mem = u₃.mem := j₁.mem
  rw [mv] at C₄ U₄
  rw [m₈] at C₁ U₁
  have hn8 : 8 * n ≤ 16 * ((n + 1) / 2) := by omega
  have b : ∀ x : Nat, x ≤ wsz → x ≤ 2 ^ 64 := fun x hx => by have := hs.nowrap; omega
  obtain W := fun (x : Nat) (hx : x + 8 * n ≤ wsz) => b _ hx
  -- After copy 6, entry 0 and entry 1, word by word.
  have E0x : VG.Proof.Mont.wordsVal u₆.mem base (ent n 0) n = VG.Proof.Mont.wordsVal s.mem base (so n ZERO) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₅ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₄ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₃ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₂ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    simpa using cpd_wv C₁ (k := 0) (w := n) (by omega)
  have E0y : VG.Proof.Mont.wordsVal u₆.mem base (ent n 0 + 8 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₅ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₄ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₃ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    have := cpd_wv C₂ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₁ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega))]
  have E0z : VG.Proof.Mont.wordsVal u₆.mem base (ent n 0 + 16 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ZERO) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₅ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₄ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    have := cpd_wv C₃ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₂ (by simp only [ent, tbN, so, ZERO]; omega) (W _ (by simp only [so, ZERO, wsz]; omega)),
      unch1_wv U₁ (by simp only [ent, tbN, so, ZERO]; omega) (W _ (by simp only [so, ZERO, wsz]; omega))]
  have E1x : VG.Proof.Mont.wordsVal u₆.mem base (ent n 1) n = VG.Proof.Mont.wordsVal s.mem base (so n RX) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₅ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    have := cpd_wv C₄ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₃ (by simp only [ent, tbN, so, RX]; omega) (W _ (by simp only [so, RX, wsz]; omega)),
      unch1_wv U₂ (by simp only [ent, tbN, so, RX]; omega) (W _ (by simp only [so, RX, wsz]; omega)),
      unch1_wv U₁ (by simp only [ent, tbN, so, RX]; omega) (W _ (by simp only [so, RX, wsz]; omega))]
  have E1y : VG.Proof.Mont.wordsVal u₆.mem base (ent n 1 + 8 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n RY) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    have := cpd_wv C₅ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₄ (by simp only [ent, tbN, so, RY]; omega) (W _ (by simp only [so, RY, wsz]; omega)),
      unch1_wv U₃ (by simp only [ent, tbN, so, RY]; omega) (W _ (by simp only [so, RY, wsz]; omega)),
      unch1_wv U₂ (by simp only [ent, tbN, so, RY]; omega) (W _ (by simp only [so, RY, wsz]; omega)),
      unch1_wv U₁ (by simp only [ent, tbN, so, RY]; omega) (W _ (by simp only [so, RY, wsz]; omega))]
  have E1z : VG.Proof.Mont.wordsVal u₆.mem base (ent n 1 + 16 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n := by
    have := cpd_wv C₆ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₅ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega)),
      unch1_wv U₄ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega)),
      unch1_wv U₃ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega)),
      unch1_wv U₂ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega)),
      unch1_wv U₁ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega))]
  -- Copies 7 and 8 keep the table.
  have T7 : ∀ x, x + 8 * n ≤ ent n 0 + 32 * pcs n → ent n 0 ≤ x →
      VG.Proof.Mont.wordsVal t.mem base x n = VG.Proof.Mont.wordsVal u₆.mem base x n := fun x h1 h2 => by
    rw [unch1_wv U₈ (by simp only [ent, tbN, so, RX] at h2 ⊢; omega) (W _ (by simp only [ent, tbN, wsz] at h1 ⊢; omega)),
      unch1_wv U₇ (by simp only [ent, tbN, so, TX] at h2 ⊢; omega) (W _ (by simp only [ent, tbN, wsz] at h1 ⊢; omega))]
  have hT1 : ent n 1 + 16 * n + 8 * n ≤ ent n 0 + 32 * pcs n := by simp only [ent, pcs]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by omega)]; exact E0x
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by omega)]; exact E0y
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by omega)]; exact E0z
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by simp only [ent]; omega)]; exact E1x
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by simp only [ent]; omega)]; exact E1y
  · rw [T7 _ hT1 (by simp only [ent]; omega)]; exact E1z
  · rw [unch1_wv U₈ (by simp only [so, TX, RX, pcs]; omega) (W _ (by simp only [so, TX, wsz]; omega))]
    simpa using (cpd_wv C₇ (k := 0) (w := n) (by omega)).trans E1x
  · rw [unch1_wv U₈ (by simp only [so, TY, RX, pcs]; omega) (W _ (by simp only [so, TY, wsz]; omega))]
    have := cpd_wv C₇ (k := n) (w := n) (by omega)
    rw [show so n TX + 8 * n = so n TY by simp only [so, TX, TY]; omega] at this
    rw [this, E1y]
  · rw [unch1_wv U₈ (by simp only [so, TZ, RX, pcs]; omega) (W _ (by simp only [so, TZ, wsz]; omega))]
    have := cpd_wv C₇ (k := 2 * n) (w := n) (by omega)
    rw [show so n TX + 8 * (2 * n) = so n TZ by simp only [so, TX, TZ]; omega,
      show ent n 1 + 8 * (2 * n) = ent n 1 + 16 * n by omega] at this
    rw [this, E1z]
  · have := cpd_wv C₈ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₇ (by simp only [ent, tbN, so, TX]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)), E1x]
  · have := cpd_wv C₈ (k := n) (w := n) (by omega)
    rw [show so n RX + 8 * n = so n RY by simp only [so, RX, RY]; omega] at this
    rw [this, unch1_wv U₇ (by simp only [ent, tbN, so, TX]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)), E1y]
  · have := cpd_wv C₈ (k := 2 * n) (w := n) (by omega)
    rw [show so n RX + 8 * (2 * n) = so n RZ by simp only [so, RX, RZ]; omega,
      show ent n 1 + 8 * (2 * n) = ent n 1 + 16 * n by omega] at this
    rw [this, unch1_wv U₇ (by simp only [ent, tbN, so, TX]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)), E1z]
  · refine (((((((U₁.trans U₂).trans U₃).trans U₄).trans U₅).trans U₆).trans U₇).trans U₈).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact ⟨_, List.mem_cons_self, Nat.le_refl _, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by simp only [ent]; omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by simp only [ent]; omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by simp only [ent]; omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
  · have a₁ : EKeep hClob [.v0] s₈ u₃ := k₁₃.mono (by decide) (fun _ h => h)
    have a₂ : EKeep hClob [.v0] u₃ v₁ := keep_of_vkeep j₁ (by decide)
    have a₃ : EKeep hClob [.v0] v₁ u₆ := k₄₆.mono (by decide) (fun _ h => h)
    have a₄ : EKeep hClob [.v0] u₆ w₁ := keep_of_vkeep l₁ (by decide)
    have a₅ : EKeep hClob [.v0] w₁ w₂ := keep_of_vkeep l₂ (by decide)
    have a₆ : EKeep hClob [.v0] w₂ u₇ := k₇'.mono (by decide) (fun _ h => h)
    have a₇ : EKeep hClob [.v0] u₇ t := k₈'.mono (by decide) (fun _ h => h)
    exact K₈.trans (a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans (a₆.trans a₇))))))

/-! ## `vg_ecw_select` -/

/-- Nibble `j` of the little-endian number whose byte `j / 2` is `b`. -/
def dgt (b : BitVec 8) (j : Nat) : Nat := if j % 2 = 1 then b.toNat / 16 else b.toNat % 16

theorem dgt_lt (b : BitVec 8) (j : Nat) : dgt b j < 16 := by
  have := b.isLt
  unfold dgt; split <;> omega

/-- The nibble, by masks: `x6 = dgt b j` from `x7 = b` and `x2 = j`. -/
theorem digit_ok {s : State} {b : BitVec 8} {j : Nat} (h7 : s.gpr .x7 = b.setWidth 64)
    (h2 : s.gpr .x2 = BitVec.ofNat 64 j) :
    WP isa (.block [.movz .x .x9 15 0, .logic .and .x .x6 .x7 .x9, .lsr .x .x7 .x7 4,
      .lsl .x .x8 .x2 63, .lsr .x .x8 .x8 63, .movz .x .x9 0 0, .sub .x .x8 .x9 .x8,
      .logic .eor .x .x7 .x7 .x6, .logic .and .x .x7 .x7 .x8, .logic .eor .x .x6 .x6 .x7]) s fun t =>
      t.gpr .x6 = BitVec.ofNat 64 (dgt b j) ∧ VKeep [.x6, .x7, .x8, .x9] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show 16 * 0 < Size.x.bits by decide,
    show (4 : Nat) < Size.x.bits by decide, show (63 : Nat) < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h7, h2]
    have hb := b.isLt
    have hm : (BitVec.ofNat 64 j <<< 63) >>> 63 = BitVec.ofNat 64 (j % 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.shiftRight_eq_div_pow]
      omega
    rw [hm]
    have c15 : (BitVec.setWidth Size.x.bits (15 : BitVec 16) <<< (16 * 0) : BitVec Size.x.bits) = BitVec.ofNat 64 15 := by decide
    have c0 : (BitVec.setWidth Size.x.bits (0 : BitVec 16) <<< (16 * 0) : BitVec Size.x.bits) = BitVec.ofNat 64 0 := by decide
    rw [c15, c0]
    have hlo : (b.setWidth 64 &&& BitVec.ofNat 64 15) = BitVec.ofNat 64 (b.toNat % 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hhi : b.setWidth 64 >>> 4 = BitVec.ofNat 64 (b.toNat / 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [hlo, hhi]
    unfold dgt
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [h]
      simp only [show ¬ (0 = 1) by decide, ite_false]
      rw [show BitVec.ofNat 64 0 - BitVec.ofNat 64 0 = 0 by decide]
      simp
    · rw [h]
      simp only [ite_true]
      rw [show BitVec.ofNat 64 0 - BitVec.ofNat 64 1 = BitVec.allOnes 64 by decide,
        BitVec.and_allOnes, BitVec.xor_comm (BitVec.ofNat 64 (b.toNat / 16)), ← BitVec.xor_assoc, BitVec.xor_self,
        BitVec.zero_xor]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]

/-- `x7` = byte `j / 2` past `x5`. -/
theorem byteAt_ok {s : State} {base : Addr} (hs : Scr s base wsz) {o j : Nat}
    (h5 : s.gpr .x5 = off base o) (h2 : s.gpr .x2 = BitVec.ofNat 64 j) (hj : o + j / 2 + 1 ≤ wsz) (hj' : j < 2 ^ 16) :
    WP isa (.block [.lsr .x .x6 .x2 1, .add .x .x5 .x5 .x6, .ldrb .x7 .x5 0]) s fun t =>
      t.gpr .x7 = (s.mem (off base (o + j / 2))).setWidth 64 ∧ VKeep [.x5, .x6, .x7] [] s t := by
  have hn := hs.nowrap
  have ha : off base o + BitVec.ofNat 64 j >>> 1 = off base (o + j / 2) := by
    rw [off, off, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hr : InRegions (s.rd ++ s.wr) (off base (o + j / 2)) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, hs.contains (d := o + j / 2) (n := 1) hj (by decide)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, addr, RegUpd.gpr_write,
    BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq, Nat.mod_one, show (0 : Nat) < 4096 * 1 by decide,
    show (1 : Nat) < Size.x.bits by decide, and_self, Option.bind_some, BitVec.add_zero,
    State.load, RegUpd.rd_write, RegUpd.wr_write, h5, h2, ha, hr, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨read1_zext _ _, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- The broadcasts: `v19 = x6` and `v28 = 1` in both lanes. -/
theorem bcast_ok (s : State) :
    WP isa (.block [.vop (.dup .d2 .v19 .x6), .movz .x .x9 1 0, .vop (.dup .d2 .v28 .x9)]) s fun t =>
      t.v .v19 = dup2 (s.gpr .x6) ∧ t.v .v28 = dup2 1 ∧ VKeep [.x9] [.v19, .v28] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, Option.map_some,
    show 16 * 0 < Size.x.bits by decide, RegUpd.gpr_write, ite_true, BitVec.setWidth_eq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun r hr => ?_⟩⟩
  · rw [RegUpd.v_setV_of_ne _ _ (show VReg.v19 ≠ .v28 by decide)]
    simp only [RegUpd.v_setV_self, RegUpd.v_write]
  · simp only [RegUpd.v_setV_self]; rfl
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setV, RegUpd.gpr_write, hr, ite_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [RegUpd.v_setV_of_ne _ _ hr.2, RegUpd.v_write, RegUpd.v_setV_of_ne _ _ hr.1]

/-- The registers `selHead` changes. -/
abbrev sClob : List Reg := [.x5, .x6, .x7, .x8, .x9, .x10, .x12, .x13, .x14]

/-- The middle of `selHead`: the digit, broadcast. -/
theorem selMid_ok {s : State} {base : Addr} (hs : Scr s base wsz) {o j : Nat}
    (h5 : s.gpr .x5 = off base o) (h2 : s.gpr .x2 = BitVec.ofNat 64 j) (hj : o + j / 2 + 1 ≤ wsz) (hj' : j < 2 ^ 16) :
    WP isa (.block [.lsr .x .x6 .x2 1, .add .x .x5 .x5 .x6, .ldrb .x7 .x5 0,
     .movz .x .x9 15 0, .logic .and .x .x6 .x7 .x9, .lsr .x .x7 .x7 4,
     .lsl .x .x8 .x2 63, .lsr .x .x8 .x8 63, .movz .x .x9 0 0, .sub .x .x8 .x9 .x8,
     .logic .eor .x .x7 .x7 .x6, .logic .and .x .x7 .x7 .x8, .logic .eor .x .x6 .x6 .x7,
     .vop (.dup .d2 .v19 .x6), .movz .x .x9 1 0, .vop (.dup .d2 .v28 .x9)]) s fun t =>
      t.v .v19 = dup2 (BitVec.ofNat 64 (dgt (s.mem (off base (o + j / 2))) j)) ∧ t.v .v28 = dup2 1 ∧
      VKeep sClob [.v19, .v28] s t := by
  rw [show ([.lsr .x .x6 .x2 1, .add .x .x5 .x5 .x6, .ldrb .x7 .x5 0,
     .movz .x .x9 15 0, .logic .and .x .x6 .x7 .x9, .lsr .x .x7 .x7 4,
     .lsl .x .x8 .x2 63, .lsr .x .x8 .x8 63, .movz .x .x9 0 0, .sub .x .x8 .x9 .x8,
     .logic .eor .x .x7 .x7 .x6, .logic .and .x .x7 .x7 .x8, .logic .eor .x .x6 .x6 .x7,
     .vop (.dup .d2 .v19 .x6), .movz .x .x9 1 0, .vop (.dup .d2 .v28 .x9)] : List Instr) =
    ([.lsr .x .x6 .x2 1, .add .x .x5 .x5 .x6, .ldrb .x7 .x5 0] ++
    [.movz .x .x9 15 0, .logic .and .x .x6 .x7 .x9, .lsr .x .x7 .x7 4,
     .lsl .x .x8 .x2 63, .lsr .x .x8 .x8 63, .movz .x .x9 0 0, .sub .x .x8 .x9 .x8,
     .logic .eor .x .x7 .x7 .x6, .logic .and .x .x7 .x7 .x8, .logic .eor .x .x6 .x6 .x7]) ++
    [.vop (.dup .d2 .v19 .x6), .movz .x .x9 1 0, .vop (.dup .d2 .v28 .x9)] from rfl,
    WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (byteAt_ok hs h5 h2 hj hj') fun s₂ ⟨e7, k₂⟩ => ?_
  refine WP.mono (digit_ok (b := s.mem (off base (o + j / 2))) (j := j) e7
    (by rw [k₂.gpr _ (by decide)]; exact h2)) fun s₃ ⟨e6, k₃⟩ => ?_
  refine WP.mono (bcast_ok s₃) fun t ⟨e19, e28, k₄⟩ => ⟨by rw [e19, e6], e28, ?_⟩
  exact ((k₂.mono (by decide) (by decide)).trans (k₃.mono (by decide) (by decide))).trans
    (k₄.mono (by decide) (fun _ h => h))

/-- The digit `d` of `k` at `x2 = j`, broadcast, and the addresses. -/
theorem selHead_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) {j : Nat} (h2 : s.gpr .x2 = BitVec.ofNat 64 j) (hj : j < 16 * n) :
    WP isa (.block selHead) s fun t =>
      t.v .v19 = dup2 (BitVec.ofNat 64 (dgt (s.mem (off base (so n K + j / 2))) j)) ∧ t.v .v28 = dup2 1 ∧
      t.gpr .x10 = BitVec.ofNat 64 (pcs n) ∧ t.gpr .x12 = BitVec.ofNat 64 (16 * pcs n) ∧
      t.gpr .x13 = off base (tbN n) ∧ t.gpr .x14 = off base (so n TX) ∧
      VKeep sClob [.v19, .v28] s t := by
  have h8 := hn.le
  rw [selHead, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (slotA_ok (base := base) (d := .x5) (i := K) hs.x0 h3 h8 (by decide) (by decide)) fun s₁ ⟨e5, k₁⟩ => ?_
  have hs₁ : Scr s₁ base wsz := ⟨by rw [k₁.gpr _ (by decide)]; exact hs.x0, by rw [k₁.wr]; exact hs.wr, hs.nowrap, hs.enc⟩
  refine WP.mono (selMid_ok hs₁ (o := so n K) (j := j) e5 (by rw [k₁.gpr _ (by decide)]; exact h2)
    (by simp only [so, K, wsz]; omega) (by omega)) fun s₂ ⟨e19, e28, k₂⟩ => ?_
  have K₂ : VKeep sClob [.v19, .v28] s s₂ := (k₁.mono (by decide) (by decide)).trans k₂
  refine WP.mono (nqS_ok (s := s₂) (n := n) (by rw [K₂.gpr _ (by decide)]; exact h3) h8)
    fun s₅ ⟨e10, e12, k₅⟩ => ?_
  have K₅ : VKeep sClob [.v19, .v28] s s₅ := K₂.trans (k₅.mono (by decide) (by decide))
  refine WP.mono (tbA_ok (base := base) (by rw [K₅.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₅.gpr _ (by decide)]; exact h3) h8) fun s₆ ⟨e13, k₆⟩ => ?_
  have K₆ : VKeep sClob [.v19, .v28] s s₆ := K₅.trans (k₆.mono (by decide) (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x14) (i := TX)
    (by rw [K₆.gpr _ (by decide)]; exact hs.x0) (by rw [K₆.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide))
    fun t ⟨e14, k₇⟩ => ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, e14, K₆.trans (k₇.mono (by decide) (by decide))⟩
  · rw [k₇.v _ (by decide), k₆.v _ (by decide), k₅.v _ (by decide), e19, k₁.mem]
  · rw [k₇.v _ (by decide), k₆.v _ (by decide), k₅.v _ (by decide), e28]
  · rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide)]; exact e10
  · rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide)]; exact e12
  · rw [k₇.gpr _ (by decide)]; exact e13

/-- The inner loop's invariant after `m = 16 - j` entries. -/
structure LInv (base : Addr) (n A d : Nat) (u : State) (j : Nat) (t : State) : Prop where
  le : j ≤ 16
  v16 : t.v .v16 = dup2 (BitVec.ofNat 64 (16 - j))
  x8 : t.gpr .x8 = off base (A + 16 * pcs n * (16 - j))
  v0 : t.v .v0 = if d < 16 - j then u.mem.read (off base (A + 16 * pcs n * d)) 16 else 0
  keep : VKeep [.x8, .x17] [.v0, .v1, .v16, .v17] u t
  x17 : t.gpr .x17 = BitVec.ofNat 64 j

/-- The 16 entries' pieces at `A`: `v0` = entry `d`'s, in constant time. -/
theorem selLoop_ok {u : State} {base : Addr} (hs : Scr u base wsz) {n A d : Nat} (hn : NOk n) (hd : d < 16)
    (hA : A + 16 * pcs n * 15 + 16 ≤ wsz) (hA16 : A % 16 = 0) (h16 : u.v .v16 = dup2 0) (h0 : u.v .v0 = 0)
    (h8 : u.gpr .x8 = off base A) (h17 : u.gpr .x17 = BitVec.ofNat 64 16)
    (h19 : u.v .v19 = dup2 (BitVec.ofNat 64 d)) (h28 : u.v .v28 = dup2 1)
    (h12 : u.gpr .x12 = BitVec.ofNat 64 (16 * pcs n)) :
    WP isa (.loop (.block [.vop (.cmeq .d2 .v17 .v16 .v19), .ldrq .v1 .x8 0, .vop (.bsel .bit .v0 .v1 .v17),
        .add .x .x8 .x8 .x12, .vop (.add .d2 .v16 .v16 .v28), .subImm .x .x17 .x17 1]) (.nonzero .x .x17)) u
      fun t => t.v .v0 = u.mem.read (off base (A + 16 * pcs n * d)) 16 ∧ VKeep [.x8, .x17] [.v0, .v1, .v16, .v17] u t := by
  have h8' := hn.le
  have hp : pcs n ≤ 12 := by simp only [pcs]; omega
  refine countLoopR_ok (r := .x17) (n := 16) (Inv := fun j t => LInv base n A d u j t) (by decide)
    (fun j t hj1 hjn I => ?_) (fun t I => ?_) (by decide)
    ⟨by decide, by rw [Nat.sub_self]; exact h16, by rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact h8,
      by rw [Nat.sub_self]; simp only [Nat.not_lt_zero, ite_false]; exact h0, VKeep.refl _ _ _, h17⟩
  · obtain ⟨_, e16, e8, e0, K, e17⟩ := I
    have hm : 16 - j < 16 := by omega
    have hv19 : t.v .v19 = dup2 (BitVec.ofNat 64 d) := by rw [K.v _ (by decide)]; exact h19
    have hv28 : t.v .v28 = dup2 1 := by rw [K.v _ (by decide)]; exact h28
    have hx12 : t.gpr .x12 = BitVec.ofNat 64 (16 * pcs n) := by rw [K.gpr _ (by decide)]; exact h12
    refine wp_vop (d := .v17) (x := if d = 16 - j then BitVec.allOnes 128 else 0)
      (by simp only [reduceVOpEval, e16, hv19, cmeq_dup2, ofNat_eq_iff (show d < 2 ^ 64 by omega) (show 16 - j < 2 ^ 64 by omega)]) ?_
    have hrd : InRegions ((t.setV .v17 (if d = 16 - j then BitVec.allOnes 128 else 0)).rd ++
        (t.setV .v17 (if d = 16 - j then BitVec.allOnes 128 else 0)).wr)
        ((t.setV .v17 (if d = 16 - j then BitVec.allOnes 128 else 0)).gpr .x8 + BitVec.ofNat 64 0) 16 := by
      simp only [RegUpd.gpr_setV, RegUpd.rd_setV, RegUpd.wr_setV, e8, BitVec.add_zero, K.wr]
      exact ⟨_, List.mem_append_right _ hs.wr, hs.contains (by
        have : 16 * pcs n * (16 - j) ≤ 16 * pcs n * 15 := Nat.mul_le_mul_left _ (by omega)
        omega) (by decide)⟩
    refine wp_ldrq (by decide) hrd ?_
    simp only [RegUpd.gpr_setV, RegUpd.mem_setV, e8, BitVec.add_zero]
    refine wp_vop (d := .v0) (x := if d = 16 - j then t.mem.read (off base (A + 16 * pcs n * (16 - j))) 16 else t.v .v0)
      (by simp only [reduceVOpEval, RegUpd.v_setV_self, RegUpd.v_setV_of_ne _ _ (show VReg.v0 ≠ .v1 by decide),
        RegUpd.v_setV_of_ne _ _ (show VReg.v0 ≠ .v17 by decide), RegUpd.v_setV_of_ne _ _ (show VReg.v17 ≠ .v1 by decide),
        bit_mask]) ?_
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, reduceVOpEval, show (1 : Nat) < 4096 by decide,
      ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.map_some, Option.some.injEq,
      exists_eq_left', RegUpd.gpr_setV, RegUpd.v_setV_of_ne _ _ (show VReg.v16 ≠ .v0 by decide),
      RegUpd.v_setV_of_ne _ _ (show VReg.v16 ≠ .v1 by decide), RegUpd.v_setV_of_ne _ _ (show VReg.v16 ≠ .v17 by decide),
      RegUpd.v_setV_of_ne _ _ (show VReg.v28 ≠ .v0 by decide), RegUpd.v_setV_of_ne _ _ (show VReg.v28 ≠ .v1 by decide),
      RegUpd.v_setV_of_ne _ _ (show VReg.v28 ≠ .v17 by decide), RegUpd.v_write, e16, hv28, map2_dup2]
    have hj' : 16 - (j - 1) = 16 - j + 1 := by omega
    have hx17 : t.gpr .x17 - 1#Size.x.bits = BitVec.ofNat 64 (j - 1) := by
      rw [e17]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [RegUpd.v_write, RegUpd.v_setV_self, hj']
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
      omega
    · simp only [RegUpd.gpr_write, RegUpd.gpr_setV, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq]
      rw [e8, hx12, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hj', Nat.mul_succ, Nat.add_assoc]
    · rw [RegUpd.v_write, RegUpd.v_setV_of_ne _ _ (show VReg.v0 ≠ .v16 by decide), RegUpd.v_write,
        RegUpd.v_setV_self, e0, K.mem, hj']
      by_cases hdm : d = 16 - j
      · subst hdm; simp
      · simp only [hdm, ite_false]
        by_cases hlt : d < 16 - j
        · simp [hlt, show d < 16 - j + 1 by omega]
        · simp [hlt, show ¬ d < 16 - j + 1 by omega]
    · refine K.trans ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun r hr => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [RegUpd.gpr_write, RegUpd.gpr_setV, hr.1, hr.2, ite_false]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [RegUpd.v_write, RegUpd.v_setV_of_ne _ _ hr.2.2.1, RegUpd.v_write, RegUpd.v_setV_of_ne _ _ hr.1,
          RegUpd.v_setV_of_ne _ _ hr.2.1, RegUpd.v_setV_of_ne _ _ hr.2.2.2]
    · simp only [RegUpd.gpr_write, ite_true, BitVec.setWidth_eq]; exact hx17
    · exact hx17
  · obtain ⟨_, _, _, e0, K, _⟩ := I
    exact ⟨by rw [e0]; simp [hd], K⟩

/-- The inner loop's start. -/
theorem selPre_ok (s : State) :
    WP isa (.block [.vop (.movi0 .v16), .vop (.movi0 .v0), .addImm .x .x8 .x13 0, .movz .x .x17 16 0]) s fun t =>
      t.v .v16 = dup2 0 ∧ t.v .v0 = 0 ∧ t.gpr .x8 = s.gpr .x13 ∧ t.gpr .x17 = BitVec.ofNat 64 16 ∧
      VKeep [.x8, .x17] [.v0, .v16] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, reduceVOpEval, Option.map_some, read_x,
    show (0 : Nat) < 4096 by decide, show 16 * 0 < Size.x.bits by decide, ite_true, RegUpd.gpr_write, ite_false,
    reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left', BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun r hr => ?_⟩⟩
  · rw [RegUpd.v_write, RegUpd.v_write, RegUpd.v_setV_of_ne _ _ (show VReg.v16 ≠ .v0 by decide),
      RegUpd.v_setV_self, dup2_zero]
  · rw [RegUpd.v_write, RegUpd.v_write, RegUpd.v_setV_self]
  · rfl
  · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, RegUpd.gpr_setV, hr.1, hr.2, ite_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [RegUpd.v_write, RegUpd.v_write, RegUpd.v_setV_of_ne _ _ hr.1, RegUpd.v_setV_of_ne _ _ hr.2]

theorem vkeep_ekeep {gs : List Reg} {ws : List VReg} {s t : State} (k : VKeep gs ws s t) : EKeep gs ws s t :=
  ⟨k.gpr, k.rd, k.wr, k.sp, k.v⟩

/-- The outer loop's invariant after `i` pieces. -/
structure SInv (base : Addr) (n d : Nat) (s₀ : State) (i : Nat) (t : State) : Prop where
  le : i ≤ pcs n
  x13 : t.gpr .x13 = off base (tbN n + 16 * i)
  x14 : t.gpr .x14 = off base (so n TX + 16 * i)
  x10 : t.gpr .x10 = BitVec.ofNat 64 (pcs n - i)
  keep : EKeep [.x8, .x10, .x13, .x14, .x17] [.v0, .v1, .v16, .v17] s₀ t
  cpd : Cpd base (so n TX) (ent n d) (16 * i) s₀.mem t.mem
  unch : Unch base [(so n TX, 16 * i)] s₀.mem t.mem

/-- `T` = entry `d`, the digit of `x2 = j`, in constant time. -/
theorem selectB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) {j : Nat} (h2 : s.gpr .x2 = BitVec.ofNat 64 j) (hj : j < 16 * n) :
    WP isa selectB s fun t =>
      Cpd base (so n TX) (ent n (dgt (s.mem (off base (so n K + j / 2))) j)) (16 * pcs n) s.mem t.mem ∧
      Unch base [(so n TX, 16 * pcs n)] s.mem t.mem ∧ EKeep hClob [.v0, .v1, .v16, .v17, .v19, .v28] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  have hp : pcs n ≤ 12 := by simp only [pcs]; omega
  have hp1 : 1 ≤ pcs n := by simp only [pcs]; omega
  have hn' := hs.nowrap
  have henc := hs.enc
  generalize hdd : dgt (s.mem (off base (so n K + j / 2))) j = d
  have hd : d < 16 := by rw [← hdd]; exact dgt_lt _ _
  refine WP.seq (WP.mono (selHead_ok hs hn h3 h2 hj) fun h ⟨e19, e28, e10, e12, e13, e14, kh⟩ => ?_)
  rw [hdd] at e19
  have hsh : Scr h base wsz := ⟨by rw [kh.gpr _ (by decide)]; exact hs.x0, by rw [kh.wr]; exact hs.wr, hn', henc⟩
  refine countLoopR_ok (r := .x10) (n := pcs n) (Inv := fun k t => SInv base n d h (pcs n - k) t)
    (by omega) (fun k t hk1 hkn I => ?_) (fun t I => ?_) hp1
    ⟨Nat.sub_le _ _, by rw [e13, Nat.sub_self, Nat.mul_zero, Nat.add_zero],
      by rw [e14, Nat.sub_self, Nat.mul_zero, Nat.add_zero], by rw [e10, Nat.sub_self, Nat.sub_zero],
      EKeep.refl _ _ _, fun t ht => absurd ht (by rw [Nat.sub_self]; omega), fun x _ => rfl⟩
  · obtain ⟨hle, f13, f14, f10, K, C, U⟩ := I
    have hi : pcs n - k < pcs n := by omega
    generalize hii : pcs n - k = i at hi f13 f14 f10 C U
    have hst : Scr t base wsz := K.scr hsh (by decide)
    refine WP.seq (WP.mono (selPre_ok t) fun u ⟨g16, g0, g8, g17, ku⟩ => ?_)
    refine WP.seq (WP.mono (selLoop_ok (u := u) (A := tbN n + 16 * i) (d := d)
      (⟨by rw [ku.gpr _ (by decide)]; exact hst.x0, by rw [ku.wr]; exact hst.wr, hn', henc⟩) hn hd
      (by simp only [tbN, pcs, wsz]; omega) (by simp only [tbN]; omega) g16 g0 (by rw [g8, f13]) g17
      (by rw [ku.v _ (by decide), K.v _ (by decide)]; exact e19)
      (by rw [ku.v _ (by decide), K.v _ (by decide)]; exact e28)
      (by rw [ku.gpr _ (by decide), K.gpr _ (by decide)]; exact e12)) fun q ⟨q0, kq⟩ => ?_)
    have hq14 : q.gpr .x14 = off base (so n TX + 16 * i) := by
      rw [kq.gpr _ (by decide), ku.gpr _ (by decide)]; exact f14
    have qm : q.mem = t.mem := by rw [kq.mem, ku.mem]
    have hsrc : off base (tbN n + 16 * i + 16 * pcs n * d) = off base (ent n d + 16 * i) := by
      simp only [ent]; congr 1; omega
    rw [hsrc, ku.mem] at q0
    rw [← List.singleton_append, WP.block_append_iff]
    refine wp_strq (by decide) (by
      rw [hq14, BitVec.add_zero, kq.wr, ku.wr, K.wr, kh.wr]
      exact ⟨_, hs.wr, hs.contains (by simp only [so, TX, wsz]; omega) (by decide)⟩) ?_
    generalize hu : ({ q with mem := q.mem.write (q.gpr .x14 + BitVec.ofNat 64 0) 16 (q.v .v0) } : State) = w
    obtain wm : w.mem = t.mem.write (off base (so n TX + 16 * i)) 16 (t.mem.read (off base (ent n d + 16 * i)) 16) := by
      rw [← hu]; simp only [hq14, q0, qm, BitVec.add_zero]
    obtain wg : ∀ r, w.gpr r = q.gpr r := fun r => by rw [← hu]
    obtain wv : ∀ r, w.v r = q.v r := fun r => by rw [← hu]
    obtain wrd : w.rd = q.rd := by rw [← hu]
    obtain wwr : w.wr = q.wr := by rw [← hu]
    obtain wsp : w.sp = q.sp := by rw [← hu]
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (16 : Nat) < 4096 by decide,
      show (1 : Nat) < 4096 by decide, ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq,
      BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    have hk : pcs n - (k - 1) = i + 1 := by omega
    have hpd : 16 * pcs n * d ≤ 16 * pcs n * 15 := Nat.mul_le_mul_left _ (by omega)
    have hx10 : w.gpr .x10 - 1#Size.x.bits = BitVec.ofNat 64 (k - 1) := by
      rw [wg, kq.gpr _ (by decide), ku.gpr _ (by decide), f10]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Size.bits]
      omega
    refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, hx10⟩
    · simp only [RegUpd.gpr_write, ite_false, reduceCtorEq, ite_true, BitVec.setWidth_eq]
      rw [wg, kq.gpr _ (by decide), ku.gpr _ (by decide), f13, hk, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        show tbN n + 16 * (i + 1) = tbN n + 16 * i + 16 by omega]
    · simp only [RegUpd.gpr_write, ite_false, reduceCtorEq, ite_true, BitVec.setWidth_eq]
      rw [wg, hq14, hk, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        show so n TX + 16 * (i + 1) = so n TX + 16 * i + 16 by omega]
    · simp only [RegUpd.gpr_write, ite_false, reduceCtorEq, ite_true, BitVec.setWidth_eq]
      rw [hx10, show pcs n - (pcs n - (k - 1)) = k - 1 by omega]
    · refine ((K.trans ((vkeep_ekeep ku).mono (by decide) (by decide))).trans ((vkeep_ekeep kq).mono (by decide) (by decide))).trans
        ⟨fun r hr => ?_, wrd, wwr, wsp, fun r _ => by simp only [RegUpd.v_write]; exact wv r⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, hr.2.1, hr.2.2.1, hr.2.2.2.1, ite_false, wg]
    · simp only [RegUpd.mem_write]; rw [wm, hk]
      exact (cpd_step hn' henc (by simp only [so, TX, wsz]; omega) (by simp only [ent, tbN, wsz]; omega)
        (by simp only [ent, so, TX, tbN]; omega) C U).1
    · simp only [RegUpd.mem_write]; rw [wm, hk]
      exact (cpd_step hn' henc (by simp only [so, TX, wsz]; omega) (by simp only [ent, tbN, wsz]; omega)
        (by simp only [ent, so, TX, tbN]; omega) C U).2
  · obtain ⟨_, _, _, _, K, C, U⟩ := I
    rw [Nat.sub_zero] at C U
    rw [kh.mem] at C U
    exact ⟨C, U, ((vkeep_ekeep kh).mono (by decide) (by decide)).trans (K.mono (by decide) (by decide))⟩

/-! ## The calls -/

theorem nl_of (r : Reg) (hr : r ∉ Reg.x30 :: hClob) : r ∉ linkRegs := fun h => hr (by
  simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide)

/-- A call of a helper, from its body's contract at the callee's entry. -/
theorem callK {name : String} {c : Prog isa} (hl : CallLink.Leaf [] c) {s : State} {ws : List VReg}
    {P : State → Prop} (h : WP isa c s.callEntry fun u => P u ∧ EKeep hClob ws s.callEntry u) :
    WP isa (.call name c) s fun u => P u ∧ EKeep (.x30 :: hClob) ws s u :=
  WP.mono (CallLink.WP.callLeaf hl h) fun _ ⟨⟨q, k⟩, _⟩ =>
    ⟨q, ⟨fun r hr => (k.gpr r fun h => hr (List.mem_cons_of_mem _ h)).trans (State.callEntry_gpr s (nl_of r hr)),
      k.rd, k.wr, k.sp, fun r hr => k.v r hr⟩⟩

/-- `callK` for a contract of two facts and the registers. -/
theorem callK2 {name : String} {c : Prog isa} (hl : CallLink.Leaf [] c) {s : State} {ws : List VReg}
    {A B : State → Prop} (h : WP isa c s.callEntry fun u => A u ∧ B u ∧ EKeep hClob ws s.callEntry u) :
    WP isa (.call name c) s fun u => A u ∧ B u ∧ EKeep (.x30 :: hClob) ws s u :=
  WP.mono (callK hl (P := fun u => A u ∧ B u) (WP.mono h fun _ ⟨a, b, k⟩ => ⟨⟨a, b⟩, k⟩)) fun _ ⟨⟨a, b⟩, k⟩ => ⟨a, b, k⟩

theorem scr_callEntry {s : State} {base : Addr} (hs : Scr s base wsz) : Scr s.callEntry base wsz :=
  ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hs.x0, hs.wr, hs.nowrap, hs.enc⟩

theorem initB_leaf : CallLink.Leaf [] initB := ⟨by lit_decide, by lit_decide⟩
theorem storeB_leaf : CallLink.Leaf [] storeB := ⟨by lit_decide, by lit_decide⟩
theorem dblB_leaf : CallLink.Leaf [] dblB := ⟨by lit_decide, by lit_decide⟩
theorem setOB_leaf : CallLink.Leaf [] setOB := ⟨by lit_decide, by lit_decide⟩
theorem selectB_leaf : CallLink.Leaf [] selectB := ⟨by lit_decide, by lit_decide⟩

theorem hDbl_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa hDbl s fun t => Cpd base (64 + 8 * n * TX) (64 + 8 * n * RX) (16 * pcs n) s.mem t.mem ∧
      Unch base [(64 + 8 * n * TX, 16 * pcs n)] s.mem t.mem ∧ EKeep (.x30 :: hClob) [.v0] s t :=
  (callK2 dblB_leaf (dblB_ok (scr_callEntry hs) hn (by rw [State.callEntry_gpr _ (by decide)]; exact h3)))

theorem hSetO_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa hSetO s fun t => Cpd base (64 + 8 * n * RX) (tbN n) (16 * pcs n) s.mem t.mem ∧
      Unch base [(64 + 8 * n * RX, 16 * pcs n)] s.mem t.mem ∧ EKeep (.x30 :: hClob) [.v0] s t :=
  (callK2 setOB_leaf (setOB_ok (scr_callEntry hs) hn (by rw [State.callEntry_gpr _ (by decide)]; exact h3)))

theorem hStore_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 16) (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa hStore s fun t => Cpd base (ent n (16 - j)) (64 + 8 * n * RX) (16 * pcs n) s.mem t.mem ∧
      Unch base [(ent n (16 - j), 16 * pcs n)] s.mem t.mem ∧ EKeep (.x30 :: hClob) [.v0] s t :=
  (callK2 storeB_leaf (storeB_ok (scr_callEntry hs) hn (by rw [State.callEntry_gpr _ (by decide)]; exact h3) hj1 hj
    (by rw [State.callEntry_gpr _ (by decide)]; exact h19)))

theorem hSelect_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) {j : Nat} (h2 : s.gpr .x2 = BitVec.ofNat 64 j) (hj : j < 16 * n) :
    WP isa hSelect s fun t =>
      Cpd base (so n TX) (ent n (dgt (s.mem (off base (so n K + j / 2))) j)) (16 * pcs n) s.mem t.mem ∧
      Unch base [(so n TX, 16 * pcs n)] s.mem t.mem ∧
      EKeep (.x30 :: hClob) [.v0, .v1, .v16, .v17, .v19, .v28] s t :=
  (callK2 selectB_leaf (selectB_ok (scr_callEntry hs) hn (by rw [State.callEntry_gpr _ (by decide)]; exact h3)
    (by rw [State.callEntry_gpr _ (by decide)]; exact h2) hj))

/-- What `vg_ecw_init` leaves: entry 0 = `(0 : 1 : 0)` from `ZERO` and `ONEP`,
entry 1, `T` and `R` = `(RX : RY : ONEP)`. -/
structure IInit (n : Nat) (base : Addr) (m₀ m : Mem) : Prop where
  e0x : VG.Proof.Mont.wordsVal m base (ent n 0) n = VG.Proof.Mont.wordsVal m₀ base (so n ZERO) n
  e0y : VG.Proof.Mont.wordsVal m base (ent n 0 + 8 * n) n = VG.Proof.Mont.wordsVal m₀ base (so n ONEP) n
  e0z : VG.Proof.Mont.wordsVal m base (ent n 0 + 16 * n) n = VG.Proof.Mont.wordsVal m₀ base (so n ZERO) n
  e1x : VG.Proof.Mont.wordsVal m base (ent n 1) n = VG.Proof.Mont.wordsVal m₀ base (so n RX) n
  e1y : VG.Proof.Mont.wordsVal m base (ent n 1 + 8 * n) n = VG.Proof.Mont.wordsVal m₀ base (so n RY) n
  e1z : VG.Proof.Mont.wordsVal m base (ent n 1 + 16 * n) n = VG.Proof.Mont.wordsVal m₀ base (so n ONEP) n
  tx : VG.Proof.Mont.wordsVal m base (so n TX) n = VG.Proof.Mont.wordsVal m₀ base (so n RX) n
  ty : VG.Proof.Mont.wordsVal m base (so n TY) n = VG.Proof.Mont.wordsVal m₀ base (so n RY) n
  tz : VG.Proof.Mont.wordsVal m base (so n TZ) n = VG.Proof.Mont.wordsVal m₀ base (so n ONEP) n
  rx : VG.Proof.Mont.wordsVal m base (so n RX) n = VG.Proof.Mont.wordsVal m₀ base (so n RX) n
  ry : VG.Proof.Mont.wordsVal m base (so n RY) n = VG.Proof.Mont.wordsVal m₀ base (so n RY) n
  rz : VG.Proof.Mont.wordsVal m base (so n RZ) n = VG.Proof.Mont.wordsVal m₀ base (so n ONEP) n
  unch : Unch base [(ent n 0, 32 * pcs n), (so n TX, 16 * pcs n), (so n RX, 16 * pcs n)] m₀ m

theorem hInit_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa hInit s fun t => IInit n base s.mem t.mem ∧ EKeep (.x30 :: hClob) [.v0] s t :=
  callK initB_leaf (P := fun u => IInit n base s.callEntry.mem u.mem)
    (WP.mono (initB_ok (scr_callEntry hs) hn (by rw [State.callEntry_gpr _ (by decide)]; exact h3))
      fun _ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, u, k⟩ =>
        ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, u⟩, k⟩)

end VG.Proof.Ecdsa.AArch64.Ecw
