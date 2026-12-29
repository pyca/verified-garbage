module

public import VerifiedGarbage.Proof.Ed25519.X86_64.CombConstants
public import VerifiedGarbage.Proof.Ed25519.X86_64.CombSelect
public import VerifiedGarbage.Proof.Ed25519.X86_64.PointSelect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import VerifiedGarbage.Proof.Ed25519.X86_64.CachedPoint
import VerifiedGarbage.Proof.Ed25519.X86_64.FieldMemory
import VerifiedGarbage.Proof.Ed25519.X86_64.Point64.Lit
import VerifiedGarbage.Proof.Ed25519.X86_64.PointMulBatch
import VerifiedGarbage.Proof.Ed25519.X86_64.PointMulCounter
import VerifiedGarbage.Proof.Ed25519.X86_64.Points
import VerifiedGarbage.Proof.Ed25519.X86_64.WindowStep
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.X25519.X86_64.AddSub
import VerifiedGarbage.Proof.X25519.X86_64.Divstep.FRow


/-!
# The comb's sign: the exchange in `xmm`, and the negation in one correction

`swapFieldX` exchanges two slots under the mask `rcx` sixteen bytes at a time,
so one mask applies to half a field element at once (`swapFieldX_ok`, which is
`cswap_ok`'s statement), and `negField` negates a slot as `2p - [x]`, which
needs one correction whatever the four words are (`negField_ok`).
-/

@[expose] public section

-- The symbolic execution's `simp only` sets include register inequalities that
-- close conjuncts of the postcondition rather than rewrite the state.
set_option linter.unusedSimpArgs false

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64
open VG.Proof.X25519 (toFe)
open VG.Proof.X25519.X86_64 (off fe val4 Outside Scr Keeps F Op clob)
open VG.Impl.X25519.X86_64 (sc)

/-! ## Sixteen bytes as two words -/

/-- A read of `8 n` bits is the read of `n` bytes. -/
private theorem readW_eq_read (m : Mem) (a : Addr) (n : Nat) : m.readW a (8 * n) = m.read a n := by
  show (m.read a (8 * n / 8)).setWidth (8 * n) = m.read a n
  rw [show 8 * n / 8 = n by omega_arith]
  exact BitVec.setWidth_eq _

/-- Byte `j` of the `n` bytes at `a`. -/
private theorem byte_readW (m : Mem) (a : Addr) {n j : Nat} (hj : j < n) :
    (m.readW a (8 * n)).extractLsb' (8 * j) 8 = m (a + BitVec.ofNat 64 j) := by
  rw [readW_eq_read]
  exact VG.Mem.extractLsb'_read m a hj

/-- The low word of the 16 bytes at `a`. -/
theorem read128_lo (m : Mem) (a : Addr) : (m.readW a 128).setWidth 64 = m.readW a 64 := by
  symm
  show (m.read a 8).setWidth 64 = _
  rw [VG.Mem.read_eq_of_bytes (n := 8) (v := (m.readW a 128).setWidth 64) fun j hj => ?_]
  · exact BitVec.setWidth_eq _
  · rw [← byte_readW m a (n := 16) (show j < 16 by omega_arith)]
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
    rw [decide_eq_true (by omega_arith : 8 * j + i < 64), Bool.true_and]

/-- The high word of the 16 bytes at `a`. -/
theorem read128_hi (m : Mem) (a : Addr) :
    (m.readW a 128).extractLsb' 64 64 = m.readW (a + BitVec.ofNat 64 8) 64 := by
  symm
  show (m.read (a + BitVec.ofNat 64 8) 8).setWidth 64 = _
  rw [VG.Mem.read_eq_of_bytes (n := 8) (v := (m.readW a 128).extractLsb' 64 64) fun j hj => ?_]
  · exact BitVec.setWidth_eq _
  · rw [Offset.add_add, ← byte_readW m a (n := 16) (show 8 + j < 16 by omega_arith)]
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
    rw [decide_eq_true (by omega_arith : 8 * j + i < 64), Bool.true_and]
    congr 1
    omega_arith

/-- Two slots hold the same field element if their halves hold the same bytes. -/
theorem fe_of_read128 {m m' : Mem} {base : Addr} {d d' : Nat}
    (h₀ : m'.readW (off base d) 128 = m.readW (off base d') 128)
    (h₁ : m'.readW (off base (d + 16)) 128 = m.readW (off base (d' + 16)) 128) :
    fe m' base d = fe m base d' := by
  have lo : ∀ (mm : Mem) (e : Nat), VG.Proof.X25519.X86_64.word mm base e =
      (mm.readW (off base e) 128).setWidth 64 := fun mm e => (read128_lo mm (off base e)).symm
  have hi : ∀ (mm : Mem) (e : Nat), VG.Proof.X25519.X86_64.word mm base (e + 8) =
      (mm.readW (off base e) 128).extractLsb' 64 64 := fun mm e => by
    show mm.readW (off base (e + 8)) 64 = _
    rw [read128_hi, off, off, Offset.add_add]
  have e24 : ∀ (mm : Mem) (e : Nat), VG.Proof.X25519.X86_64.word mm base (e + 24) =
      (mm.readW (off base (e + 16)) 128).extractLsb' 64 64 := fun mm e => by
    rw [show e + 24 = e + 16 + 8 by omega_arith, hi mm (e + 16)]
  have e0 : VG.Proof.X25519.X86_64.word m' base d = VG.Proof.X25519.X86_64.word m base d' := by
    rw [lo m' d, lo m d', h₀]
  have e1 : VG.Proof.X25519.X86_64.word m' base (d + 8) =
      VG.Proof.X25519.X86_64.word m base (d' + 8) := by rw [hi m' d, hi m d', h₀]
  have e2 : VG.Proof.X25519.X86_64.word m' base (d + 16) =
      VG.Proof.X25519.X86_64.word m base (d' + 16) := by rw [lo m' (d + 16), lo m (d' + 16), h₁]
  have e3 : VG.Proof.X25519.X86_64.word m' base (d + 24) =
      VG.Proof.X25519.X86_64.word m base (d' + 24) := by rw [e24 m' d, e24 m d', h₁]
  simp only [fe, e0, e1, e2, e3]

/-! ## The exchange of two neighbouring slots -/

/-- `mask` and `cmask` are the same mask. -/
private theorem mask_eq_cmask (sw : Bool) : VG.Proof.X25519.X86_64.mask sw = cmask sw := by
  cases sw <;> rfl

/-- `x ⊕ ((x ⊕ y) ∧ m)` is `y` under an all-ones mask and `x` under a zero one. -/
private theorem sel_xor (x y : BitVec 128) (sw : Bool) :
    x ^^^ ((x ^^^ y) &&& cmask128 sw) = if sw then y else x := by
  cases sw
  · rw [show cmask128 false = 0 from rfl, show (if false then y else x) = x from rfl]
    ext i hi
    simp
  · rw [show cmask128 true = BitVec.allOnes 128 from rfl, BitVec.and_allOnes,
      show (if true then y else x) = y from rfl]
    ext i hi
    cases hb : x[i] <;> simp [hb]

/-- `y ⊕ ((x ⊕ y) ∧ m)` is `x` under an all-ones mask and `y` under a zero one. -/
private theorem sel_xor' (x y : BitVec 128) (sw : Bool) :
    y ^^^ ((x ^^^ y) &&& cmask128 sw) = if sw then x else y := by
  rw [BitVec.xor_comm x y]; exact sel_xor y x sw

/-- A 16-byte write read back. -/
private theorem readW_writeW_self128 (m : Mem) (a : Addr) (v : BitVec 128) :
    (m.writeW a v).readW a 128 = v := Mem.readW_writeW_self m a 16 v (by omega_arith)

/-- The 16 bytes at `base + d` are readable. -/
private theorem rd128 {s : State} {base : Addr} (hs : Scratch s base) {d : Nat}
    (hd : d + 16 ≤ 8192) : InRegions (s.rd ++ s.wr) (off base d) 16 :=
  ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base _ hd (by have := hs.nowrap; omega_arith)⟩

/-- The 16 bytes at `base + d` are writable. -/
private theorem wr128 {s : State} {base : Addr} (hs : Scratch s base) {d : Nat}
    (hd : d + 16 ≤ 8192) : InRegions s.wr (off base d) 16 :=
  ⟨_, hs.wr, Offset.contains_base _ hd (by have := hs.nowrap; omega_arith)⟩

/-- `setXmm` keeps the symbols. -/
private theorem syms_setXmm (s : State) (r : XReg) (v : BitVec 128) :
    (s.setXmm r v).syms = s.syms := rfl

/-- The exchange's loads and masking: `xmm0` and `xmm1` hold the 16 bytes at
`d` and at `e`, exchanged if the mask in `xmm15` is all ones. -/
theorem swapPieceXPre_ok {s : State} {base : Addr} (hs : Scratch s base) {d e : Nat}
    (hd : d + 16 ≤ 8192) (he : e + 16 ≤ 8192) {sw : Bool} (hx : s.xmm .xmm15 = cmask128 sw) :
    WP isa (.block [.movdquLoad .xmm0 (sc d), .movdquLoad .xmm1 (sc e),
      .xop (.bin .movdqa .xmm2 .xmm0), .xop (.bin .pxor .xmm2 .xmm1),
      .xop (.bin .pand .xmm2 .xmm15), .xop (.bin .pxor .xmm0 .xmm2),
      .xop (.bin .pxor .xmm1 .xmm2)]) s fun t =>
      t.xmm .xmm0 = (if sw then s.mem.readW (off base e) 128
        else s.mem.readW (off base d) 128) ∧
      t.xmm .xmm1 = (if sw then s.mem.readW (off base d) 128
        else s.mem.readW (off base e) 128) ∧
      t.xmm .xmm15 = s.xmm .xmm15 ∧
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms := by
  have rdd := rd128 hs hd
  have rde := rd128 hs he
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, XBinOp.eval,
    State.load128, VG.Proof.X25519.X86_64.ea_sc, hs.rdi, rdd, rde, ite_true, Option.map_some,
    Option.some.injEq, exists_eq_left', RegUpd.xmm_setXmm_self, RegUpd.gpr_setXmm,
    RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm, syms_setXmm,
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm0 = XReg.xmm1 by decide),
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm0 = XReg.xmm2 by decide),
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm1 = XReg.xmm0 by decide),
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm15 = XReg.xmm0 by decide),
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm15 = XReg.xmm1 by decide),
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm15 = XReg.xmm2 by decide),
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm1 = XReg.xmm2 by decide),
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm2 = XReg.xmm0 by decide),
    RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm15 = XReg.xmm2 by decide)]
  rw [hx]
  refine ⟨sel_xor _ _ _, sel_xor' _ _ _, ?_⟩
  and_intros <;> trivial

/-- A 16-byte store. -/
theorem st128_ok {s : State} {base : Addr} (hs : Scratch s base) {d : Nat} (hd : d + 16 ≤ 8192)
    (r : XReg) :
    WP isa (.block [.movdquStore (sc d) r]) s fun t =>
      t.mem = s.mem.writeW (off base d) (s.xmm r) ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧
      t.wr = s.wr ∧ t.xmm = s.xmm ∧ t.syms = s.syms := by
  have hw := wr128 hs hd
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.store128,
    VG.Proof.X25519.X86_64.ea_sc, hs.rdi, hw, ite_true, Option.some.injEq, exists_eq_left']
  and_intros <;> trivial

/-- `swapPieceX`: the 16 bytes at `d` and at `e` exchanged under the mask in
`xmm15`. -/
theorem swapPieceX_ok {s : State} {base : Addr} (hs : Scratch s base) {d e : Nat}
    (hd : d + 16 ≤ 8192) (he : e + 16 ≤ 8192) (hde : d + 16 ≤ e) {sw : Bool}
    (hx : s.xmm .xmm15 = cmask128 sw) :
    WP isa (.block (swapPieceX d e)) s fun t =>
      t.mem.readW (off base d) 128 = (if sw then s.mem.readW (off base e) 128
        else s.mem.readW (off base d) 128) ∧
      t.mem.readW (off base e) 128 = (if sw then s.mem.readW (off base d) 128
        else s.mem.readW (off base e) 128) ∧
      Outside base d (e + 16 - d) s.mem t.mem ∧
      (∀ k, k + 16 ≤ 8192 → (k + 16 ≤ d ∨ (d + 16 ≤ k ∧ k + 16 ≤ e) ∨ e + 16 ≤ k) →
        t.mem.readW (off base k) 128 = s.mem.readW (off base k) 128) ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.xmm .xmm15 = s.xmm .xmm15 ∧
      t.syms = s.syms := by
  have hn := hs.nowrap
  have hsep : Mem.Sep (off base d) (128 / 8) (off base e) (128 / 8) :=
    Offset.sep base (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  rw [show swapPieceX d e = [.movdquLoad .xmm0 (sc d), .movdquLoad .xmm1 (sc e),
      .xop (.bin .movdqa .xmm2 .xmm0), .xop (.bin .pxor .xmm2 .xmm1),
      .xop (.bin .pand .xmm2 .xmm15), .xop (.bin .pxor .xmm0 .xmm2),
      .xop (.bin .pxor .xmm1 .xmm2)] ++
      ([.movdquStore (sc d) .xmm0] ++ [.movdquStore (sc e) .xmm1]) from rfl,
    WP.block_append_iff]
  refine WP.mono (swapPieceXPre_ok hs hd he hx) fun u ⟨u0, u1, ux, ug, um, urd, uwr, usy⟩ => ?_
  have hsu : Scratch u base := ⟨by rw [ug]; exact hs.rdi, uwr ▸ hs.wr, hn⟩
  rw [WP.block_append_iff]
  refine WP.mono (st128_ok hsu hd .xmm0) fun v ⟨vm, vg, vrd, vwr, vx, vsy⟩ => ?_
  have hsv : Scratch v base := ⟨by rw [vg]; exact hsu.rdi, vwr ▸ hsu.wr, hn⟩
  refine WP.mono (st128_ok hsv he .xmm1) fun t ⟨tm, tg, trd, twr, tx, tsy⟩ => ?_
  have hm : t.mem = (s.mem.writeW (off base d) (u.xmm .xmm0)).writeW (off base e) (u.xmm .xmm1) := by
    rw [tm, vm, um, vx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm, Mem.readW_writeW_sep hsep (by omega_arith), readW_writeW_self128, u0]
  · rw [hm, readW_writeW_self128, u1]
  · rw [hm]
    exact ((writeW128_outside s.mem base _ (by omega_arith)).mono (Nat.le_refl _) (by omega_arith)).trans
      ((writeW128_outside _ base _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
  · intro k hk hsep'
    rw [hm, Mem.readW_writeW_sep (Offset.sep base (by omega_arith) (by omega_arith) (by omega_arith)) (by omega_arith),
      Mem.readW_writeW_sep (Offset.sep base (by omega_arith) (by omega_arith) (by omega_arith)) (by omega_arith)]
  · rw [tg, vg, ug]
  · rw [trd, vrd, urd]
  · rw [twr, vwr, uwr]
  · rw [tx, vx]; exact ux
  · rw [tsy, vsy, usy]

/-- `swapFieldX`: the slots `a` and `b = a + 1` exchanged under the mask `rcx`. -/
theorem swapFieldX_ok {s : State} {base : Addr} (hs : Scratch s base) (a b : Slot)
    (hab : b.val = a.val + 1) (ha : offset a + 64 ≤ 768) {sw : Bool}
    (hm : s.gpr .rcx = VG.Proof.X25519.X86_64.mask sw) :
    WP isa (.block (swapFieldX (offset a))) s fun t =>
      Keep base s t ∧ t.gpr .rcx = s.gpr .rcx ∧ env t.mem base = swapEnv a b sw (env s.mem base) ∧
      Outside base (offset a) 64 s.mem t.mem := by
  have hb : offset b = offset a + 32 := by simp only [offset, hab]; omega_arith
  have hne : a ≠ b := fun h => by rw [h] at hab; omega_arith
  rw [swapFieldX, List.append_assoc, WP.block_append_iff]
  refine WP.mono (combDupMask_ok s (b := sw) (by rw [hm, mask_eq_cmask])) fun u ⟨ux, uk⟩ => ?_
  have hsu : Scratch u base := ⟨(uk.gpr _ List.not_mem_nil).trans hs.rdi, uk.wr ▸ hs.wr, hs.nowrap⟩
  rw [WP.block_append_iff]
  refine WP.mono (swapPieceX_ok hsu (sw := sw) (d := offset a) (e := offset a + 32)
    (by omega_arith) (by omega_arith) (by omega_arith) ux) fun v ⟨v0, v1, vO, vE, vg, vrd, vwr, vx, vsy⟩ => ?_
  rw [uk.mem] at v0 v1 vE
  have hsv : Scratch v base := ⟨by rw [vg]; exact hsu.rdi, vwr ▸ hsu.wr, hs.nowrap⟩
  refine WP.mono (swapPieceX_ok hsv (sw := sw) (d := offset a + 16) (e := offset a + 48)
    (by omega_arith) (by omega_arith) (by omega_arith) (by rw [vx]; exact ux)) fun t ⟨t0, t1, tO, tE, tg, trd, twr, _, tsy⟩ => ?_
  -- the four halves of the two slots, and the memory outside them
  have hv64 : Outside base (offset a) 64 s.mem v.mem :=
    fun x hx => (vO x (by omega_arith)).trans (congrFun uk.mem x)
  have ht64 : Outside base (offset a) 64 v.mem t.mem := fun x hx => tO x (by omega_arith)
  have hmem : Outside base (offset a) 64 s.mem t.mem := hv64.trans ht64
  have keep : Keep base s t := by
    refine ⟨fun r hr => ?_, ?_, ?_, fun x hx => hmem x (by
      have := a.isLt; simp only [offset] at *; omega_arith)⟩
    · rw [tg, vg, uk.gpr r (by simp)]
    · rw [trd, vrd, uk.rd]
    · rw [twr, vwr, uk.wr]
  refine ⟨keep, ?_, ?_, hmem⟩
  · rw [tg, vg, uk.gpr _ (by simp)]
  · -- the four halves, and the slots elsewhere
    have ha0 : t.mem.readW (off base (offset a)) 128 =
        (if sw then s.mem.readW (off base (offset a + 32)) 128
        else s.mem.readW (off base (offset a)) 128) := by
      rw [tE (offset a) (by omega_arith) (by omega_arith), v0]
    have ha1 : t.mem.readW (off base (offset a + 16)) 128 =
        (if sw then s.mem.readW (off base (offset a + 48)) 128
        else s.mem.readW (off base (offset a + 16)) 128) := by
      rw [t0, vE (offset a + 48) (by omega_arith) (by omega_arith), vE (offset a + 16) (by omega_arith) (by omega_arith)]
    have hb0 : t.mem.readW (off base (offset a + 32)) 128 =
        (if sw then s.mem.readW (off base (offset a)) 128
        else s.mem.readW (off base (offset a + 32)) 128) := by
      rw [tE (offset a + 32) (by omega_arith) (by omega_arith), v1]
    have hb1 : t.mem.readW (off base (offset a + 48)) 128 =
        (if sw then s.mem.readW (off base (offset a + 16)) 128
        else s.mem.readW (off base (offset a + 48)) 128) := by
      rw [t1, vE (offset a + 16) (by omega_arith) (by omega_arith), vE (offset a + 48) (by omega_arith) (by omega_arith)]
    funext i
    have hswa : swapEnv a b sw (env s.mem base) a =
        (if sw then env s.mem base b else env s.mem base a) := by simp [swapEnv, hne]
    have hswb : swapEnv a b sw (env s.mem base) b =
        (if sw then env s.mem base a else env s.mem base b) := by simp [swapEnv, hne]
    have hswo : ∀ j : Slot, j ≠ a → j ≠ b → swapEnv a b sw (env s.mem base) j =
        env s.mem base j := fun j hja hjb => by simp [swapEnv, hja, hjb]
    by_cases hia : i = a
    · subst hia
      rw [hswa]
      cases sw
      · simp only [Bool.false_eq_true, ↓reduceIte] at ha0 ha1 ⊢
        exact congrArg toFe (fe_of_read128 ha0 ha1)
      · simp only [↓reduceIte] at ha0 ha1 ⊢
        simp only [env, hb]
        exact congrArg toFe (fe_of_read128 ha0 ha1)
    · by_cases hib : i = b
      · subst hib
        rw [hswb]
        cases sw
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb0 hb1 ⊢
          simp only [env, hb]
          exact congrArg toFe (fe_of_read128 hb0 hb1)
        · simp only [↓reduceIte] at hb0 hb1 ⊢
          simp only [env, hb]
          exact congrArg toFe (fe_of_read128 hb0 hb1)
      · rw [hswo i hia hib]
        refine congrArg toFe (hmem.fe ?_ (by simp only [offset]; have := i.isLt; omega_arith))
        have := i.isLt; have := a.isLt; have := b.isLt
        simp only [offset] at *
        rcases Nat.lt_trichotomy i.val a.val with h | h | h
        · left; omega_arith
        · exact absurd (Fin.ext h) hia
        · rcases Nat.lt_trichotomy i.val b.val with h' | h' | h'
          · omega_arith
          · exact absurd (Fin.ext h') hib
          · right; omega_arith

/-! ## The negation in one correction -/

open VG.Spec.X25519 (P) in
/-- The constant `2p` in four words. -/
private theorem val4_twoP : val4 (BitVec.ofNat 64 (2 ^ 64 - 38)) (BitVec.allOnes 64)
    (BitVec.allOnes 64) (BitVec.allOnes 64) = 2 * P := by
  simp only [VG.Proof.X25519.X86_64.val4, BitVec.toNat_ofNat, BitVec.toNat_allOnes, P]
  decide

open VG.Spec.X25519 (P) in
/-- `negWords`: `r8`–`r11` is `2p - [x]`, which is `-[x]` modulo `p`, for any
four words at `x`. -/
theorem negWords_ok {s : State} {base : Addr} (hs : Scr s base) {x : Nat}
    (hx : VG.Proof.X25519.X86_64.Slot x) :
    WP isa (.block (negWords x)) s fun t =>
      (val4 (t.gpr .r8) (t.gpr .r9) (t.gpr .r10) (t.gpr .r11) + fe s.mem base x) % P = 0 ∧
      Keeps [.rax, .r8, .r9, .r10, .r11] s t := by
  have hw8 := VG.Proof.X25519.X86_64.ld_sc hs (d := x) (by omega)
  have hw9 := VG.Proof.X25519.X86_64.ld_sc hs (d := x + 8) (by omega)
  have hw10 := VG.Proof.X25519.X86_64.ld_sc hs (d := x + 16) (by omega)
  have hw11 := VG.Proof.X25519.X86_64.ld_sc hs (d := x + 24) (by omega)
  rw [negWords, WP.block_append_iff]
  refine WP.mono (show WP isa (.block
      [.movImm64 .r8 (BitVec.ofNat 64 (2 ^ 64 - 38)), .alu .sub .r8 (.mem (sc x)),
        .movImm64 .r9 (BitVec.allOnes 64), .alu .sbb .r9 (.mem (sc (x + 8))),
        .movImm64 .r10 (BitVec.allOnes 64), .alu .sbb .r10 (.mem (sc (x + 16))),
        .movImm64 .r11 (BitVec.allOnes 64), .alu .sbb .r11 (.mem (sc (x + 24))),
        .alu .sbb .rax (.reg .rax), .alu .and .rax (.imm 38)]) s fun t =>
      ∃ β : Nat, β ≤ 1 ∧
        val4 (t.gpr .r8) (t.gpr .r9) (t.gpr .r10) (t.gpr .r11) + fe s.mem base x =
          2 * P + 2 ^ 256 * β ∧
        (t.gpr .rax).toNat = 38 * β ∧
        Keeps [.rax, .r8, .r9, .r10, .r11] s t from ?_)
    fun u ⟨β, hβ, he, hr, hk⟩ => ?_
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load64,
      VG.Proof.X25519.X86_64.ea_sc, hs.rdi, hw8, hw9, hw10, hw11,
      RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags,
      RegUpd.cf_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg,
      RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.mem_arithFlags, ite_true, ite_false,
      reduceCtorEq, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
    refine ⟨_, Bool.toNat_le _, ?_, VG.Proof.X25519.X86_64.mask38 _ _, fun r hr => ?_, rfl, rfl, rfl⟩
    · have e := VG.Proof.X25519.X86_64.chain_sub (BitVec.ofNat 64 (2 ^ 64 - 38))
        (BitVec.allOnes 64) (BitVec.allOnes 64) (BitVec.allOnes 64)
        (VG.Proof.X25519.X86_64.word s.mem base x)
        (VG.Proof.X25519.X86_64.word s.mem base (x + 8))
        (VG.Proof.X25519.X86_64.word s.mem base (x + 16))
        (VG.Proof.X25519.X86_64.word s.mem base (x + 24))
      rw [val4_twoP] at e
      exact e
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
        hr.2.2.2.2, ite_false]
  · have hsu := hs.of_keeps hk (by decide)
    refine WP.mono (VG.Proof.X25519.X86_64.borrow38_ok u) fun t ⟨c, hc, he2, _, hk2⟩ => ?_
    refine ⟨?_, hk.trans (hk2.mono (by simp))⟩
    have b8 := (t.gpr .r8).isLt
    have b9 := (t.gpr .r9).isLt
    have b10 := (t.gpr .r10).isLt
    have b11 := (t.gpr .r11).isLt
    have c8 := (u.gpr .r8).isLt
    have c9 := (u.gpr .r9).isLt
    have c10 := (u.gpr .r10).isLt
    have c11 := (u.gpr .r11).isLt
    have hfe : fe s.mem base x < 2 ^ 256 := by
      have := (VG.Proof.X25519.X86_64.word s.mem base x).isLt
      have := (VG.Proof.X25519.X86_64.word s.mem base (x + 8)).isLt
      have := (VG.Proof.X25519.X86_64.word s.mem base (x + 16)).isLt
      have := (VG.Proof.X25519.X86_64.word s.mem base (x + 24)).isLt
      simp only [VG.Proof.X25519.X86_64.fe, VG.Proof.X25519.X86_64.val4]
      omega_arith
    simp only [VG.Proof.X25519.X86_64.val4] at he he2 ⊢
    rw [hr] at he2
    -- `c = 0`: the difference stays above `38 β`
    have hc0 : c = 0 := by simp only [P] at he; omega_arith
    subst hc0
    simp only [P] at he ⊢
    omega_arith

/-- The selection: `r8`–`r11` keep the negation if the mask `rcx` is all ones,
and are the words at `x` otherwise (`cmove`, since `test` sets `ZF` exactly
for a zero mask). -/
theorem negSel_ok {s : State} {base : Addr} (hs : Scr s base) {x : Nat}
    (hx : VG.Proof.X25519.X86_64.Slot x) {sw : Bool}
    (hm : s.gpr .rcx = VG.Proof.X25519.X86_64.mask sw) :
    WP isa (.block [.alu .test .rcx (.reg .rcx), .cmov .e .r8 (.mem (sc x)),
      .cmov .e .r9 (.mem (sc (x + 8))), .cmov .e .r10 (.mem (sc (x + 16))),
      .cmov .e .r11 (.mem (sc (x + 24)))]) s fun t =>
      val4 (t.gpr .r8) (t.gpr .r9) (t.gpr .r10) (t.gpr .r11) =
        (if sw then val4 (s.gpr .r8) (s.gpr .r9) (s.gpr .r10) (s.gpr .r11)
        else fe s.mem base x) ∧
      Keeps [.r8, .r9, .r10, .r11] s t := by
  have hw8 := VG.Proof.X25519.X86_64.ld_sc hs (d := x) (by omega)
  have hw9 := VG.Proof.X25519.X86_64.ld_sc hs (d := x + 8) (by omega)
  have hw10 := VG.Proof.X25519.X86_64.ld_sc hs (d := x + 16) (by omega)
  have hw11 := VG.Proof.X25519.X86_64.ld_sc hs (d := x + 24) (by omega)
  have hz : ∀ b : Bool, (VG.Proof.X25519.X86_64.mask b &&& VG.Proof.X25519.X86_64.mask b == 0) =
      !b := by decide
  cases sw
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execCmov, eval,
      State.load64, VG.Proof.X25519.X86_64.ea_sc, hs.rdi, hm, hz, hw8, hw9, hw10, hw11,
      RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.zf_arithFlags, RegUpd.zf_setReg,
      RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg, RegUpd.rd_arithFlags,
      RegUpd.wr_arithFlags, RegUpd.mem_arithFlags, Bool.not_false, Bool.not_true, ite_true,
      ite_false, Bool.false_eq_true, reduceCtorEq, Option.map_some, Option.bind_some,
      Option.some.injEq, exists_eq_left']
    refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
      ite_false]
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execCmov, eval,
      State.load64, VG.Proof.X25519.X86_64.ea_sc, hs.rdi, hm, hz, hw8, hw9, hw10, hw11,
      RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.zf_arithFlags, RegUpd.zf_setReg,
      RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg, RegUpd.rd_arithFlags,
      RegUpd.wr_arithFlags, RegUpd.mem_arithFlags, Bool.not_false, Bool.not_true, ite_true,
      ite_false, Bool.false_eq_true, reduceCtorEq, Option.map_some, Option.bind_some,
      Option.some.injEq, exists_eq_left']
    refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
      ite_false]

open VG.Spec.X25519 (P) in
/-- `negField`: the field element at `x` negated if the mask `rcx` is all
ones, and unchanged otherwise. -/
theorem negField_ok {s : State} {base : Addr} (hs : Scr s base) {x : Nat}
    (hx : VG.Proof.X25519.X86_64.Slot x) {sw : Bool}
    (hm : s.gpr .rcx = VG.Proof.X25519.X86_64.mask sw) :
    WP isa (.block (negField x)) s fun t =>
      Op base x s t ∧ t.gpr .rcx = s.gpr .rcx ∧
      F t.mem base x = (if sw then -(F s.mem base x) else F s.mem base x) := by
  rw [negField, List.append_assoc, WP.block_append_iff]
  refine WP.mono (negWords_ok hs hx) fun u ⟨hu, hk⟩ => ?_
  have hsu := hs.of_keeps hk (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (negSel_ok hsu hx (sw := sw) (by rw [hk.1 .rcx (by decide), hm]))
    fun v ⟨hv, hk2⟩ => ?_
  have hsv := hsu.of_keeps hk2 (by decide)
  refine WP.mono (VG.Proof.X25519.X86_64.store4_ok hsv hx) fun t ⟨tm, tg, trd, twr⟩ => ?_
  refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [clob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    have h2 : r ∉ [Reg.r8, Reg.r9, Reg.r10, Reg.r11] := by
      simp [hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]
    have h1 : r ∉ [Reg.rax, Reg.r8, Reg.r9, Reg.r10, Reg.r11] := by
      simp [hr.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]
    rw [tg, hk2.1 r h2, hk.1 r h1]
  · rw [trd, hk2.2.2.1, hk.2.2.1]
  · rw [twr, hk2.2.2.2, hk.2.2.2]
  · rw [tm, hk2.2.1, hk.2.1]
    exact VG.Proof.X25519.X86_64.st4_outside _ _ (by omega) _ _ _ _
  · rw [tg, hk2.1 .rcx (by decide), hk.1 .rcx (by decide)]
  · rw [show F t.mem base x = VG.Proof.X25519.toFe
      (val4 (v.gpr .r8) (v.gpr .r9) (v.gpr .r10) (v.gpr .r11)) from by
      rw [F, tm, VG.Proof.X25519.X86_64.fe_st4 _ _ (by omega)], hv, hk.2.1]
    cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte, F]
    · simp only [↓reduceIte, F]
      have h0 : VG.Proof.X25519.toFe (val4 (u.gpr .r8) (u.gpr .r9) (u.gpr .r10) (u.gpr .r11)) =
          VG.Proof.X25519.toFe 0 - VG.Proof.X25519.toFe (fe s.mem base x) :=
        VG.Proof.X25519.toFe_sub (by simp only [hu, Nat.zero_mod])
      rw [h0, VG.Proof.X25519.toFe_zero]; grind

/-- `negField_ok` for the whole scratch (the comb's regions), by running it on
the first 4096 bytes. -/
theorem negFieldWide_ok {s : State} {base : Addr} (hs : Scratch s base) {x : Nat}
    (hx : VG.Proof.X25519.X86_64.Slot x) {sw : Bool}
    (hm : s.gpr .rcx = VG.Proof.X25519.X86_64.mask sw) :
    WP isa (.block (negField x)) s fun t =>
      Op base x s t ∧ t.gpr .rcx = s.gpr .rcx ∧
      F t.mem base x = (if sw then -(F s.mem base x) else F s.mem base x) := by
  let narrow := s.withRegions s.rd [⟨base, 4096⟩]
  have hn : Scr narrow base := ⟨hs.rdi, List.mem_singleton_self _, by have := hs.nowrap; omega_arith⟩
  obtain ⟨tr, t, he, hop, hc, hv⟩ := negField_ok hn hx hm
  have cw : Covers [⟨base, 4096⟩] s.wr := by
    apply Covers.of_sub
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨⟨base, 8192⟩, hs.wr, 0, (BitVec.add_zero base).symm, by change 0 + 4096 ≤ 8192; decide⟩
  refine ⟨tr, t.withRegions s.rd s.wr, ?_, ⟨hop.gpr, rfl, rfl, hop.mem⟩, hc, hv⟩
  have e := VG.X86_64.Exec.widen he (Covers.append (fun _ _ h => h) cw) cw
  simpa only [narrow, State.withRegions_withRegions, State.withRegions_rd,
    State.withRegions_self] using e

end VG.Proof.Ed25519.X86_64

end

/-! Merged from `Proof.Ed25519.X86_64.CombDigit`. -/

@[expose] public section

section
/-!
# The comb's digits

Step `c` reads the chunk of comb `c % 13` in round `c / 13`, whose bits, expanded one per
byte at byte 768 of the scratch, are 4 apart from bit `combPos c` on (`combIndex`), by
Horner's rule. `rbx` holds `combPos c`, or `264 - c / 13` before a round's doubling (`combCount`).
-/

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64
open VG.Proof.X25519.X86_64 (off ofs Keeps clob Outside)

theorem combPos_lt {c : Nat} (hc : c < 52) : combPos c < 20 * (c % 13) + 4 := by unfold combPos; omega_arith

theorem combIndex_ok (s : State) {k p : Nat} (hk : k < 13) (hp : 20 * k ≤ p) (hp' : p < 20 * k + 4)
    (hb : s.gpr .rbx = BitVec.ofNat 64 p) :
    WP isa (.block combIndex) s fun t => t.gpr .rcx = BitVec.ofNat 64 p ∧
      t.gpr .r9 = BitVec.ofNat 64 k ∧ Keeps [.rcx, .r9] s t := by
  have h8 : 1 ≤ 8 ∧ 8 ≤ 63 := by decide
  have h2 : 1 ≤ 2 ∧ 2 ≤ 63 := by decide
  obtain ⟨j, hj, rfl⟩ : ∃ j < 4, p = 20 * k + j := ⟨p - 20 * k, by omega_arith, by omega_arith⟩
  apply WP.of_runBlock
  simp only [combIndex, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execShift, execAlu,
    RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hb, h8, h2, and_self,
    ite_true, ite_false, reduceCtorEq, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · clear hb h8 h2 hp hp'; revert k j; decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem combBit_ea {s : State} {base : Addr} (hs : Scratch s base) {p : Nat}
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 p) (t : Nat) :
    s.ea { base := .rdi, index := some .rcx, disp := 768 + (t : Int) } =
      off base (768 + (p + t)) := by
  simp only [State.ea, hs.rdi, hrcx, BitVec.mul_one]
  rw [show (768 : Int) + (t : Int) = ((768 + t : Nat) : Int) by omega_arith, BitVec.ofInt_natCast,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (off base) (by omega_arith)

theorem loadBit_ok {s : State} {base : Addr} (hs : Scratch s base) {S p : Nat}
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 p)
    (hb : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2))
    (dst : Reg) (t : Nat) (ht : p + t < 256) :
    WP isa (.block [combBit dst t]) s fun u =>
      u.gpr dst = BitVec.ofNat 64 ((S / 2 ^ (p + t)) % 2) ∧ Keeps [dst] s u := by
  obtain hr : InRegions (s.rd ++ s.wr) (off base (768 + (p + t))) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  obtain bit : (s.mem (off base (768 + (p + t)))).setWidth 64 =
      BitVec.ofNat 64 ((S / 2 ^ (p + t)) % 2) := by
    rw [hb _ ht]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_arith
  apply WP.of_runBlock
  simp only [combBit, runBlock_cons, runStep_some, runBlock_nil, exec, State.load8,
    combBit_ea hs hrcx, hr, bit, ite_true, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setReg_self]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem addRax_ok (s : State) (r : Reg) :
    WP isa (.block [.alu .add .rax (.reg r)]) s fun u =>
      u.gpr .rax = s.gpr .rax + s.gpr r ∧ Keeps [.rax] s u := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
  refine ⟨trivial, fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq, ite_false]

theorem combDigit_ok {s : State} {base : Addr} (hs : Scratch s base) {S p : Nat} (hp : p + 12 < 256)
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 p) (hrax : s.gpr .rax = BitVec.ofNat 64 (bit S (p + 16)))
    (hb : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)) :
    WP isa (.block combDigit) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (chunk S p) ∧ Keeps [.rax, .rdx] s t := by
  rw [show combDigit = [.alu .add .rax (.reg .rax)] ++ ([combBit .rdx 12] ++
      ([.alu .add .rax (.reg .rdx)] ++ ([.alu .add .rax (.reg .rax)] ++ ([combBit .rdx 8] ++
      ([.alu .add .rax (.reg .rdx)] ++ ([.alu .add .rax (.reg .rax)] ++ ([combBit .rdx 4] ++
      ([.alu .add .rax (.reg .rdx)] ++ ([.alu .add .rax (.reg .rax)] ++ ([combBit .rdx 0] ++
      [.alu .add .rax (.reg .rdx)])))))))))) from rfl]
  obtain keep : ∀ {x y : State} {rs : List Reg}, Keeps rs x y → (∀ r ∈ rs, r = .rax ∨ r = .rdx) →
      Keeps [.rax, .rdx] x y := fun k h => ⟨fun r hr => k.1 r (fun hm => by
        rcases h r hm with rfl | rfl <;> simp at hr), k.2⟩
  obtain tr : ∀ {x y z : State}, Keeps [.rax, .rdx] x y → Keeps [.rax, .rdx] y z →
      Keeps [.rax, .rdx] x z := fun a b => ⟨fun r hr => (b.1 r hr).trans (a.1 r hr),
        b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩
  obtain st : ∀ {x : State}, Keeps [.rax, .rdx] s x → Scratch x base ∧
      x.gpr .rcx = BitVec.ofNat 64 p ∧
      ∀ q < 256, x.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2) := fun k =>
    ⟨⟨(k.1 _ (by decide)).trans hs.rdi, k.2.2.2 ▸ hs.wr, hs.nowrap⟩,
      (k.1 _ (by decide)).trans hrcx, fun q hq => by rw [k.2.1]; exact hb q hq⟩
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok s .rax) fun a' ⟨a'v, ka₂⟩ => ?_
  obtain ka'' := keep ka₂ (by simp)
  obtain ⟨hsa, hca, hba⟩ := st ka''
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hsa hca hba .rdx 12 (by omega_arith)) fun b ⟨b3, kb⟩ => ?_
  obtain kb' := tr ka'' (keep kb (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok b .rdx) fun b' ⟨b'v, kb₂⟩ => ?_
  obtain kb'' := tr kb' (keep kb₂ (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok b' .rax) fun c ⟨cv, kc⟩ => ?_
  obtain kc' := tr kb'' (keep kc (by simp))
  obtain ⟨hsc, hcc, hbc⟩ := st kc'
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hsc hcc hbc .rdx 8 (by omega_arith)) fun d ⟨d2, kd⟩ => ?_
  obtain kd' := tr kc' (keep kd (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok d .rdx) fun e ⟨ev, ke⟩ => ?_
  obtain ke' := tr kd' (keep ke (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok e .rax) fun f ⟨fv, kf⟩ => ?_
  obtain kf' := tr ke' (keep kf (by simp))
  obtain ⟨hsf, hcf, hbf⟩ := st kf'
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hsf hcf hbf .rdx 4 (by omega_arith)) fun g ⟨g1, kg⟩ => ?_
  obtain kg' := tr kf' (keep kg (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok g .rdx) fun h ⟨hv, kh⟩ => ?_
  obtain kh' := tr kg' (keep kh (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok h .rax) fun u ⟨uv, ku⟩ => ?_
  obtain ku' := tr kh' (keep ku (by simp))
  obtain ⟨hsu, hcu, hbu⟩ := st ku'
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hsu hcu hbu .rdx 0 (by omega_arith)) fun w ⟨w0, kw⟩ => ?_
  obtain kw' := tr ku' (keep kw (by simp))
  refine WP.mono (addRax_ok w .rdx) fun t ⟨tv, kt⟩ => ⟨?_, tr kw' (keep kt (by simp))⟩
  rw [tv, w0, kw.1 _ (by decide), uv, hv, g1, kg.1 _ (by decide), fv, ev, d2, kd.1 _ (by decide), cv,
    b'v, b3, kb.1 _ (by decide), a'v, hrax, Nat.add_zero, chunk]
  obtain l0 := VG.Proof.Ed25519.HComb.bit_lt S p
  obtain l1 := VG.Proof.Ed25519.HComb.bit_lt S (p + 4)
  obtain l2 := VG.Proof.Ed25519.HComb.bit_lt S (p + 8)
  obtain l3 := VG.Proof.Ed25519.HComb.bit_lt S (p + 12)
  obtain l4 := VG.Proof.Ed25519.HComb.bit_lt S (p + 16)
  simp only [bit] at l0 l1 l2 l3 l4 ⊢
  generalize S / 2 ^ p % 2 = b0 at *
  generalize S / 2 ^ (p + 4) % 2 = b1 at *
  generalize S / 2 ^ (p + 8) % 2 = b2 at *
  generalize S / 2 ^ (p + 12) % 2 = b3 at *
  generalize S / 2 ^ (p + 16) % 2 = b4 at *
  simp only [← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega_using [l0, l1, l2, l3, l4])

theorem regCmp_ok (s : State) (r : Reg) (c k : Nat) (hc : c < 64) (hk : k < 64)
    (hb : s.gpr r = BitVec.ofNat 64 c) :
    WP isa (.block [.alu .cmp r (.imm (BitVec.ofNat 32 k))]) s fun t =>
      t.zf = some (decide (c = k)) ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  obtain he : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
    have : ∀ k < 64, (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by decide
    exact this k hk
  obtain hz : (BitVec.ofNat 64 c - BitVec.ofNat 64 k == 0) = decide (c = k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega_using [hc, hk]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    RegUpd.zf_arithFlags, hb, he, hz, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, rfl, rfl, rfl, rfl⟩

theorem rbxCmp_ok (s : State) (c k : Nat) (hc : c < 512) (hk : k < 512) (hb : s.gpr .rbx = BitVec.ofNat 64 c) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 k))]) s fun t =>
      t.zf = some (decide (c = k)) ∧ t.cf = some (decide (c < k)) ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧
      t.wr = s.wr := by
  obtain he : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
    have : ∀ k < 512, (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by decide +kernel
    exact this k hk
  obtain hz : (BitVec.ofNat 64 c - BitVec.ofNat 64 k == 0) = decide (c = k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega_using [hc, hk]
  obtain hl : decide ((BitVec.ofNat 64 c).toNat < (BitVec.ofNat 64 k).toNat) = decide (c < k) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith), Nat.mod_eq_of_lt (by omega_arith)]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    RegUpd.zf_arithFlags, RegUpd.cf_arithFlags, hb, he, hz, hl, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, trivial, rfl, rfl, rfl, rfl⟩

/-- `rbx -= k`. -/
theorem rbxSub_ok (s : State) {c k : Nat} (hc : c < 512) (hk : k ≤ c) (hb : s.gpr .rbx = BitVec.ofNat 64 c) :
    WP isa (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 k))]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 (c - k) ∧ Keeps [.rbx] s t := by
  have he : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
    have : ∀ k < 512, (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by decide +kernel
    exact this k (Nat.lt_of_le_of_lt hk hc)
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, RegUpd.gpr_setReg,
    RegUpd.gpr_arithFlags, hb, he, Option.bind_some, Option.some.injEq, exists_eq_left', ite_true]
  refine ⟨by rw [Offset.ofNat_sub_ofNat hk], fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- `rbx += 20`, compared with `k`. -/
theorem rbxNext_ok (s : State) {c k : Nat} (hc : c < 300) (hk : k < 512) (hb : s.gpr .rbx = BitVec.ofNat 64 c) :
    WP isa (.block [.alu .add .rbx (.imm 20), .alu .cmp .rbx (.imm (BitVec.ofNat 32 k))]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 (c + 20) ∧ t.zf = some (decide (c + 20 = k)) ∧ Keeps [.rbx] s t := by
  rw [show ([.alu .add .rbx (.imm 20), .alu .cmp .rbx (.imm (BitVec.ofNat 32 k))] : List Instr) =
    [.alu .add .rbx (.imm 20)] ++ [.alu .cmp .rbx (.imm (BitVec.ofNat 32 k))] from rfl, WP.block_append_iff]
  have ha : BitVec.ofNat 64 c + (20 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (c + 20) := by
    rw [show (20 : BitVec 32).signExtend 64 = BitVec.ofNat 64 20 from rfl, BitVec.ofNat_add]
  have hadd : WP isa (.block [.alu .add .rbx (.imm 20)]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 (c + 20) ∧ Keeps [.rbx] s t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, RegUpd.gpr_setReg,
      RegUpd.gpr_arithFlags, hb, ha, Option.bind_some, Option.some.injEq, exists_eq_left', ite_true]
    refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  refine WP.mono hadd fun a ⟨av, ka⟩ => ?_
  exact WP.mono (rbxCmp_ok a (c + 20) k (by omega_arith) hk av) fun t ⟨tz, _, tg, tm, tr, tw⟩ =>
    ⟨by rw [tg]; exact av, tz, fun r hr => by rw [tg]; exact ka.1 r hr, tm.trans ka.2.1, tr.trans ka.2.2.1,
      tw.trans ka.2.2.2⟩

/-- `rbx` before step `c`: past the last comb of the round before for a round's first comb. -/
def combCount (c : Nat) : Nat := if c % 13 = 0 then 264 - c / 13 else combPos c

theorem combCount_facts : ∀ c < 52, combCount c < 300 ∧ (260 ≤ combCount c ↔ c % 13 = 0) ∧
    (c % 13 = 0 → 261 ≤ combCount c ∧ combCount c - 261 = combPos c) ∧
    combPos c + 20 = combCount (c + 1) ∧ (combPos c + 20 = 260 ↔ c + 1 = 52) := by
  decide +kernel

/-- The chunk of comb `k` whose bits begin at `p`, in one of its four rounds. -/
theorem combChunk_ok {s : State} {base : Addr} (hs : Scratch s base) {S k p : Nat} (hk : k < 13)
    (hp : 20 * k ≤ p) (hp' : p < 20 * k + 4) (hS : S < 2 ^ 256) (h9 : s.gpr .r9 = BitVec.ofNat 64 k)
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 p)
    (hbits : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)) :
    WP isa combChunk s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (chunk S p) ∧ Keeps [.rax, .rdx] s t := by
  rw [combChunk]
  refine WP.seq (WP.mono (regCmp_ok s .r9 k 12 (by omega_arith) (by decide) h9) fun a ⟨az, ag, am, ar, aw⟩ => ?_)
  obtain hsa : Scratch a base := ⟨by rw [ag]; exact hs.rdi, aw ▸ hs.wr, hs.nowrap⟩
  obtain ka : Keeps [.rax, .rdx] s a := ⟨fun r _ => by rw [ag], am, ar, aw⟩
  obtain hca : a.gpr .rcx = BitVec.ofNat 64 p := by rw [ag]; exact hrcx
  obtain hba : ∀ q < 256, a.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2) := by
    rw [am]; exact hbits
  obtain hite : WP isa (.ite .e (.block [.alu32 .xor .rax (.reg .rax)]) (.block [combBit .rax 16])) a fun b =>
      b.gpr .rax = BitVec.ofNat 64 (bit S (p + 16)) ∧ Keeps [.rax] a b := by
    refine WP.ite (decide (k = 12)) (by simp only [eval, az]) (fun h => ?_) (fun h => ?_)
    · have h12 : k = 12 := of_decide_eq_true h
      refine WP.mono (VG.Proof.X25519.X86_64.movZero_ok a .rax) fun b ⟨bv, kb⟩ => ⟨?_, kb⟩
      have : S / 2 ^ (p + 16) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) (by omega_arith)))
      rw [bv, bit, this]
      rfl
    · have h12 : k ≠ 12 := of_decide_eq_false h
      exact loadBit_ok hsa hca hba .rax 16 (by omega_arith)
  refine WP.seq (WP.mono hite fun b ⟨bv, kb⟩ => ?_)
  refine WP.mono (combDigit_ok (S := S) (p := p) (hsa.of_keeps kb (by decide)) (by omega_arith)
    ((kb.1 _ (by decide)).trans hca) bv (by rw [kb.2.1]; exact hba)) fun t ⟨tv, kt⟩ => ⟨tv, ?_⟩
  exact ⟨fun r hr => (kt.1 r hr).trans ((kb.1 r (by simp at hr ⊢; exact hr.1)).trans (ka.1 r hr)),
    kt.2.1.trans (kb.2.1.trans ka.2.1), kt.2.2.1.trans (kb.2.2.1.trans ka.2.2.1),
    kt.2.2.2.trans (kb.2.2.2.trans ka.2.2.2)⟩

end VG.Proof.Ed25519.X86_64
end

/-! Merged from `Proof.Ed25519.X86_64.CombSign`. -/
section
/-!
# The chunks' entries and signs

`combSign` turns the chunk `n` into its entry's magnitude `mag n`, one more than the entry's index, in
`rax`, and the mask of its sign, at byte `combSignMask`; `combNeg` negates the
selected cached point in slots 4–7 under that mask.
-/

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64
open VG.Proof.X25519.X86_64 (off ofs Keeps clob Outside)

/-- The mask of the sign of the chunk `n`: all ones if its top bit is clear. -/
def signMask (n : Nat) : BitVec 64 := if n < 16 then BitVec.allOnes 64 else 0

private theorem sign_fact : ∀ n < 32,
    ((BitVec.ofNat 64 n - (16 : BitVec 32).signExtend 64 ^^^
        0#64 - (BitVec.ofBool (decide ((BitVec.ofNat 64 n).toNat <
          ((16 : BitVec 32).signExtend 64).toNat))).setWidth 64) +
      (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (mag n)) ∧
    0#64 - (BitVec.ofBool (decide ((BitVec.ofNat 64 n).toNat <
      ((16 : BitVec 32).signExtend 64).toNat))).setWidth 64 = signMask n := by
  decide +kernel

theorem combSign_ok {s : State} {base : Addr} (hs : Scratch s base) {n : Nat} (hn : n < 32)
    (hax : s.gpr .rax = BitVec.ofNat 64 n) :
    WP isa (.block combSign) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (mag n) ∧ t.mem.readW (off base combSignMask) 64 = signMask n ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      Outside base combSignMask 8 s.mem t.mem := by
  obtain hw : InRegions s.wr (off base combSignMask) 8 :=
    ⟨_, hs.wr, Offset.contains_base _ (by simp only [combSignMask]; omega_arith) (by simp only [combSignMask]; omega_arith)⟩
  apply WP.of_runBlock
  simp only [combSign, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    State.store64, Proof.X25519.X86_64.ea_sc, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.cf_setReg, RegUpd.cf_arithFlags, RegUpd.wr_setReg, RegUpd.wr_arithFlags,
    RegUpd.mem_setReg, RegUpd.mem_arithFlags, hs.rdi, hax, hw, ite_true, ite_false, reduceCtorEq,
    BitVec.sub_self, Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨(sign_fact n hn).1, ?_, fun r h1 h2 => ?_, rfl, trivial, ?_⟩
  · rw [Mem.readW_writeW_self64]; exact (sign_fact n hn).2
  · simp only [h1, h2, ite_false]
  · exact VG.Proof.X25519.X86_64.writeW_outside _ _ _ (by simp only [combSignMask]; omega_arith)

/-! ## The negation -/

variable {fld : Arith} [EdArith fld]

theorem loadSignMask_ok {s : State} {base : Addr} (hs : Scratch s base) {m : BitVec 64}
    (hm : s.mem.readW (off base combSignMask) 64 = m) :
    WP isa (.block [.mov .rcx (.mem (Impl.X25519.X86_64.sc combSignMask))]) s fun t =>
      t.gpr .rcx = m ∧ Keeps [.rcx] s t := by
  obtain hr : InRegions (s.rd ++ s.wr) (off base combSignMask) 8 :=
    ⟨_, List.mem_append_right _ hs.wr,
      Offset.contains_base _ (by simp only [combSignMask]; omega_arith) (by simp only [combSignMask]; omega_arith)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, State.load64,
    Proof.X25519.X86_64.ea_sc, RegUpd.gpr_setReg, hs.rdi, hr, hm, ite_true, Option.map_some,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem signMask_eq (n : Nat) : signMask n = Proof.X25519.X86_64.mask (decide (n < 16)) := by
  by_cases h : n < 16 <;> simp [signMask, Proof.X25519.X86_64.mask, h]

theorem combNeg_ok {s : State} {base : Addr} (hs : Scratch s base) {n : Nat}
    (hm : s.mem.readW (off base combSignMask) 64 = signMask n) :
    WP isa (.block combNeg) s fun t =>
      point (env t.mem base) 4 5 6 7 = (if n < 16 then negCached (point (env s.mem base) 4 5 6 7)
        else point (env s.mem base) 4 5 6 7) ∧ Keep base s t ∧
      (∀ i : Slot, (i.val < 4 ∨ 10 ≤ i.val) → env t.mem base i = env s.mem base i) ∧
      Outside base (offset 4) 96 s.mem t.mem := by
  rw [combNeg, List.append_assoc, WP.block_append_iff]
  refine WP.mono (loadSignMask_ok hs (m := signMask n) hm) fun b ⟨bc, kb⟩ => ?_
  obtain hsb := hs.of_keeps kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (swapFieldX_ok hsb 4 5 (by decide) (by decide) (sw := decide (n < 16))
    (by rw [bc, signMask_eq])) fun u ⟨ku, uc, uv, uo⟩ => ?_
  obtain hsu := hsb.of_keep ku
  refine WP.mono (negFieldWide_ok hsu (x := offset 6) (by decide) (sw := decide (n < 16))
    (by rw [uc, bc, signMask_eq])) fun t ⟨tOp, _, tF⟩ => ?_
  obtain kbk : Keep base s b := ⟨fun r hr => kb.1 r (fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide)),
    kb.2.2.1, kb.2.2.2, by rw [kb.2.1]; exact Outside.refl _ _ _ _⟩
  obtain ktOp : Keep base u t :=
    ⟨tOp.gpr, tOp.rd, tOp.wr, fun x hx => tOp.mem x (by simp only [offset] at *; omega_arith)⟩
  obtain henv : ∀ i : Slot, i ≠ 6 → env t.mem base i = env u.mem base i := fun i hi =>
    congrArg VG.Proof.X25519.toFe (tOp.mem.fe (by
      have := i.isLt
      simp only [offset] at *
      rcases Nat.lt_trichotomy i.val 6 with h | h | h
      · left; omega_arith
      · exact absurd (Fin.ext h) hi
      · right; omega_arith) (by simp only [offset]; have := i.isLt; omega_arith))
  obtain hbs : env b.mem base = env s.mem base := by rw [kb.2.1]
  obtain hu : env u.mem base = swapEnv 4 5 (decide (n < 16)) (env s.mem base) := by rw [uv, hbs]
  obtain h6 : env u.mem base 6 = env s.mem base 6 := by rw [hu]; simp [swapEnv]
  obtain e4 : env t.mem base 4 = (if n < 16 then env s.mem base 5 else env s.mem base 4) := by
    rw [henv 4 (by decide), hu]; by_cases h : n < 16 <;> simp [swapEnv, h]
  obtain e5 : env t.mem base 5 = (if n < 16 then env s.mem base 4 else env s.mem base 5) := by
    rw [henv 5 (by decide), hu]; by_cases h : n < 16 <;> simp [swapEnv, h]
  obtain e7 : env t.mem base 7 = env s.mem base 7 := by
    rw [henv 7 (by decide), hu]; simp [swapEnv]
  obtain e6 : env t.mem base 6 = (if n < 16 then 0 - env s.mem base 6 else env s.mem base 6) := by
    show VG.Proof.X25519.X86_64.F t.mem base (offset 6) = _
    rw [tF]
    by_cases h : n < 16
    · simp only [h, decide_true, ↓reduceIte]
      rw [show VG.Proof.X25519.X86_64.F u.mem base (offset 6) = env u.mem base 6 from rfl, h6,
        zero_sub]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show VG.Proof.X25519.X86_64.F u.mem base (offset 6) = env u.mem base 6 from rfl, h6]
  refine ⟨?_, (kbk.trans ku).trans ktOp, fun i hi => ?_, ?_⟩
  · by_cases h : n < 16
    · simp only [point, e4, e5, e6, e7, h, ↓reduceIte, negCached]
    · simp only [point, e4, e5, e6, e7, h, ↓reduceIte]
  · have hi6 : i ≠ 6 := fun h => by subst h; simp at hi
    obtain hi4 : i ≠ 4 := fun h => by subst h; simp at hi
    obtain hi5 : i ≠ 5 := fun h => by subst h; simp at hi
    rw [henv i hi6, hu]
    simp [swapEnv, hi4, hi5]
  · have hsb : Outside base (offset 4) 96 s.mem b.mem := by rw [kb.2.1]; exact Outside.refl _ _ _ _
    exact (hsb.trans (uo.mono (by decide) (by decide))).trans (tOp.mem.mono (by decide) (by decide))

end VG.Proof.Ed25519.X86_64
end

/-!
# The comb's loop

After step `c`, the accumulator represents `[v]B` for `v = combVal S c`; at `c = 52` that is
the scalar (`combVal_sum`).
-/

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64 VG.Proof.Ed25519 Edwards
open VG.Proof.X25519.X86_64 (off ofs Keeps clob Outside)

variable {fld : Arith} [EdArith fld]

/-! ## Counters -/

/-! ## A step -/

/-- The loop's invariant, after `c` steps. -/
structure CombInv (s₀ : State) (base T : Addr) (S c : Nat) (s : State) : Prop where
  bound : c ≤ 52
  scratch : Scratch s base
  counter : s.gpr .rbx = BitVec.ofNat 64 (combCount c)
  d : env s.mem base 16 = Spec.Ed25519.d
  bits : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)
  value : Rep (point (env s.mem base) 0 1 2 3) (combVal S c • baseAff)
  keep : PowersKeep base 56 7368 s₀ s
  tbl : CombTbl s T

theorem bits_far {base : Addr} {q : Nat} (hq : q < 256) :
    ofs base (off base (768 + q)) = 768 + q := Proof.X25519.X86_64.ofs_off' base (by omega_arith)

/-- The affine addition's body (`vg_ed25519_r64_add_affine_ext`'s): the point in slots 0–3 plus `q`,
whose affine cached form is in slots 4–6. -/
theorem affBody_ok {s : State} {base : Addr} (hs : Scratch s base) (q : Spec.Ed25519.Point)
    (hq : (⟨env s.mem base 4, env s.mem base 5, env s.mem base 6, 2⟩ : Spec.Ed25519.Point) = cache q) :
    WP isa (Point64.bodies fld).aff s fun t => Keep base s t ∧ point (env t.mem base) 0 1 2 3 =
        Spec.Ed25519.pointAdd (point (env s.mem base) 0 1 2 3) q ∧
      (∀ i : Slot, 16 ≤ i.val → env t.mem base i = env s.mem base i) :=
  WP.mono (Point64.fn_keep hs pointAddAffineOps Point64.addAffineFn_keeps (by decide)) fun t ⟨kt, vt⟩ => by
    rw [vt]
    exact ⟨kt, pointAddAffine_eval _ q hq, pointAddAffine_high _⟩

/-- A doubling, the body of `vg_ed25519_r64_double_ext`: `[2]` of the point in slots 0–3. -/
theorem dblBody_ok {s : State} {base : Addr} {a : EPoint dZ} (hs : Scratch s base)
    (ha : Rep (point (env s.mem base) 0 1 2 3) a) :
    WP isa ((Point64.bodies fld).dbl true) s fun t => Rep (point (env t.mem base) 0 1 2 3) ((2 : Nat) • a) ∧
      (∀ i : Slot, 16 ≤ i.val → env t.mem base i = env s.mem base i) ∧ DoubleKeep base s t := by
  refine WP.mono (PtOk.dbl (pt := Point64.bodies fld) hs true)
    fun t ⟨kt, vt⟩ => ⟨?_, fun i hi => by rw [vt]; exact point_ops_high _ (by decide) _ i hi,
      ⟨fun r _ hc => kt.gpr r hc, kt.rd, kt.wr, kt.mem⟩⟩
  rw [vt, two_nsmul]
  exact (dblOps_rep _ true ha.proj).2 rfl

/-- `r8` = the magnitude in `rax`, and `rdx` = the table index in `r9`. -/
theorem combMagIdx_ok (s : State) {m j : Nat} (ha : s.gpr .rax = BitVec.ofNat 64 m)
    (h9 : s.gpr .r9 = BitVec.ofNat 64 j) :
    WP isa (.block [.mov .r8 (.reg .rax), .mov .rdx (.reg .r9)]) s fun t =>
      t.gpr .r8 = BitVec.ofNat 64 m ∧ t.gpr .rdx = BitVec.ofNat 64 j ∧ Keeps [.r8, .rdx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, RegUpd.gpr_setReg, ha, h9,
    ite_true, ite_false, reduceCtorEq, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, hr.1, hr.2, ite_false]

/-- The entry of step `c`'s chunk added to the accumulator. -/
theorem combAdd_ok {sel : List Instr} (hsel : SelOk sel) {b : State} {base T : Addr} {S c : Nat} {v : ℤ}
    (hsb : Scratch b base) (bc : b.gpr .rbx = BitVec.ofNat 64 (combPos c)) (bd : env b.mem base 16 = Spec.Ed25519.d)
    (bbits : ∀ q < 256, b.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2))
    (bv : Rep (point (env b.mem base) 0 1 2 3) (v • baseAff)) (tb : CombTbl b T)
    (hfar : TblFar base T) (hc : c < 52) (hS : S < 2 ^ 256) :
    WP isa (combAdd sel (Point64.bodies fld)) b fun t => Scratch t base ∧ t.gpr .rbx = BitVec.ofNat 64 (combPos c) ∧
      env t.mem base 16 = Spec.Ed25519.d ∧
      (∀ q < 256, t.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)) ∧
      Rep (point (env t.mem base) 0 1 2 3) ((v + dig (c % 13) (chunk S (combPos c))) • baseAff) ∧
      PowersKeep base 56 7368 b t ∧ CombTbl t T := by
  -- The chunk's first bit and its table.
  rw [combAdd]
  obtain hk : c % 13 < 13 := Nat.mod_lt _ (by decide)
  refine WP.seq (WP.mono_syms (combIndex_ok b hk (Nat.le_add_right _ _) (combPos_lt hc) bc) fun e ⟨ec, e9, ke⟩ esy => ?_)
  obtain hse : Scratch e base := hsb.of_keeps ke (by decide)
  obtain ec' : e.gpr .rbx = BitVec.ofNat 64 (combPos c) := by rw [ke.1 _ (by decide)]; exact bc
  -- The chunk.
  refine WP.seq (WP.mono_syms (combChunk_ok (S := S) (p := combPos c) hse hk (Nat.le_add_right _ _) (combPos_lt hc) hS e9 ec
    (by rw [ke.2.1]; exact bbits))
    fun f ⟨fax, kf⟩ fsy => ?_)
  obtain kbf : PowersKeep base 56 7368 b f :=
    (PowersKeep.of_keeps ke (by decide)).trans (PowersKeep.of_keeps kf (by decide))
  obtain te : CombTbl f T := tb.keep hfar kbf (by rw [fsy, esy])
  obtain hn : chunk S (combPos c) < 32 := chunk_lt _ _
  generalize hcn : chunk S (combPos c) = n at *
  clear hcn
  obtain hmag : 1 ≤ mag n ∧ mag n ≤ 16 := by unfold mag; split <;> omega_arith
  obtain hsf : Scratch f base := hse.of_keeps kf (by decide)
  -- Its sign and magnitude, and the table's entry.
  apply WP.seq
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (combSign_ok (n := n) hsf hn fax)
    fun f' ⟨f'ax, f'm, f'g, f'r, f'w, f'mem⟩ f'sy => ?_
  obtain hsf' : Scratch f' base := ⟨(f'g _ (by decide) (by decide)).trans hsf.rdi, f'w ▸ hsf.wr, hsf.nowrap⟩
  obtain f'c : f'.gpr .rbx = BitVec.ofNat 64 (combPos c) := by
    rw [f'g _ (by decide) (by decide), kf.1 _ (by decide)]; exact ec'
  obtain f'9 : f'.gpr .r9 = BitVec.ofNat 64 (c % 13) := by
    rw [f'g _ (by decide) (by decide), kf.1 _ (by decide)]; exact e9
  rw [WP.block_append_iff]
  refine WP.mono_syms (combMagIdx_ok f' f'ax f'9) fun g ⟨g8, gx, kg⟩ gsy => ?_
  obtain hsg : Scratch g base := hsf'.of_keeps kg (by decide)
  obtain ksg : PowersKeep base 56 7368 f g :=
    (⟨fun r _ _ hcl => f'g r (by rintro rfl; exact hcl (by decide)) (by rintro rfl; exact hcl (by decide)),
        f'r, f'w, TableFrame.table (f'mem.mono (by simp only [combSignMask]; omega_arith)
          (by simp only [combSignMask]; omega_arith))⟩ : PowersKeep base 56 7368 f f').trans
      (PowersKeep.of_keeps kg (by decide))
  obtain tg : CombTbl g T := te.keep hfar ksg (by rw [gsy, f'sy])
  rw [WP.block_append_iff]
  refine WP.mono_syms (hsel hsg tg hk hmag.1 hmag.2 gx g8)
    fun u ⟨uq, uo, ug, ur, uw, usy⟩ _ => ?_
  obtain hsu : Scratch u base := ⟨by rw [ug _ (by decide) (by decide) (by decide)]; exact hsg.rdi,
    by rw [uw]; exact hsg.wr, hsg.nowrap⟩
  obtain ku : Keep base g u := ⟨fun r hr => ug r (fun h => hr (by subst h; decide))
      (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)), ur, uw,
    uo.mono (by decide) (by decide)⟩
  obtain gsm : g.mem.readW (off base combSignMask) 64 = signMask (n) := by
    rw [kg.2.1]; exact f'm
  obtain usm : u.mem.readW (off base combSignMask) 64 = signMask (n) :=
    (uo.word (d := combSignMask) (Or.inr (by simp only [combSignMask, offset]; omega_arith))
      (by simp only [combSignMask]; omega_arith)).trans gsm
  obtain tu : CombTbl u T := tg.keep hfar (PowersKeep.of_keep ku) usy
  -- Negated for a negative digit.
  refine WP.mono_syms (combNeg_ok hsu usm) fun u' ⟨u'q, ku', ue', u'o⟩ u'sy => ?_
  obtain hsu' : Scratch u' base := hsu.of_keep ku'
  obtain eu : ∀ x : Slot, (x.val < 4 ∨ 16 ≤ x.val) → env u'.mem base x = env b.mem base x := fun x hx => by
    obtain hux : env u.mem base x = env g.mem base x := by
      simp only [env]
      exact Outside_F uo (by simp only [offset]; omega_arith) (by simp only [offset]; omega_arith)
    rw [ue' x (by omega_arith), hux, kg.2.1, table_env f'mem (by simp only [combSignMask]; omega_arith), kf.2.1, ke.2.1]
  obtain ud : env u'.mem base 16 = Spec.Ed25519.d := (eu 16 (by decide)).trans bd
  obtain up : point (env u'.mem base) 0 1 2 3 = point (env b.mem base) 0 1 2 3 := by
    simp only [point, eu 0 (by decide), eu 1 (by decide), eu 2 (by decide), eu 3 (by decide)]
  obtain ⟨q, hq₀, -, hrq⟩ := combEntry_ok (c % 13) n hk hn
  obtain hsel : (⟨env u.mem base 4, env u.mem base 5, env u.mem base 6, 2⟩ : Spec.Ed25519.Point) =
      combCached (c % 13) (mag n) := by
    obtain e4 := uq 0 (by decide); have e5 := uq 1 (by decide); have e6 := uq 2 (by decide)
    simp only [combField] at e4 e5 e6
    obtain t2 : (combCached (c % 13) (mag n)).T = 2 := by
      simp only [combCached]; split <;> rfl
    show (⟨Proof.X25519.X86_64.F u.mem base (offset 4), Proof.X25519.X86_64.F u.mem base (offset 5),
      Proof.X25519.X86_64.F u.mem base (offset 6), 2⟩ : Spec.Ed25519.Point) = _
    rw [show offset 5 = offset 4 + 32 * 1 from rfl, show offset 6 = offset 4 + 32 * 2 from rfl,
      show offset 4 = offset 4 + 32 * 0 from rfl, e4, e5, e6, ← t2]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  obtain hq : (⟨env u'.mem base 4, env u'.mem base 5, env u'.mem base 6, 2⟩ : Spec.Ed25519.Point) = cache q := by
    obtain hx := congrArg Spec.Ed25519.Point.X u'q
    obtain hy := congrArg Spec.Ed25519.Point.Y u'q
    obtain hz := congrArg Spec.Ed25519.Point.Z u'q
    rw [← hq₀, ← hsel]
    by_cases hlt : n < 16
    · simp only [hlt, ↓reduceIte, point, negCached] at hx hy hz ⊢
      simp only [hx, hy, hz]
    · simp only [hlt, ↓reduceIte, point] at hx hy hz ⊢
      simp only [hx, hy, hz]
  -- The addition.
  refine WP.mono_syms (affBody_ok (fld := fld) hsu' q hq) fun t ⟨kv, vp, vh⟩ vsy => ?_
  obtain kbu : PowersKeep base 56 7368 b u' :=
    ((((PowersKeep.of_keeps ke (by decide)).trans (PowersKeep.of_keeps kf (by decide))).trans ksg).trans
      (PowersKeep.of_keep ku)).trans (PowersKeep.of_keep ku')
  refine ⟨hsu'.of_keep kv, ?_, by rw [vh 16 (by decide), ud], fun x hx => ?_, ?_,
    kbu.trans (PowersKeep.of_keep kv), tu.keep hfar ((PowersKeep.of_keep ku').trans (PowersKeep.of_keep kv))
      (by rw [vsy, u'sy])⟩
  · rw [kv.gpr _ (by decide), ku'.gpr _ (by decide), ug _ (by decide) (by decide) (by decide),
      kg.1 _ (by decide), f'c]
  · have hb := bits_far (base := base) hx
    rw [kv.mem _ (by rw [hb]; omega_arith), ku'.mem _ (by rw [hb]; omega_arith),
      uo _ (by rw [hb]; simp only [offset]; omega_arith), kg.2.1,
      f'mem _ (by rw [hb]; simp only [combSignMask]; omega_arith), kf.2.1, ke.2.1]
    exact bbits x hx
  · rw [vp, up, add_smul]
    exact pointAdd_rep bv hrq

theorem combStep_ok {sel : List Instr} (hsel : SelOk sel) {s₀ s : State} {base T : Addr} {S c : Nat}
    (h : CombInv s₀ base T S c s) (hfar : TblFar base T) (hc : c < 52) (hS : S < 2 ^ 256) :
    WP isa (combStep sel (Point64.bodies fld)) s fun t => t.zf = some (decide (c + 1 = 52)) ∧
      CombInv s₀ base T S (c + 1) t := by
  rw [combStep]
  obtain ⟨n1, n2, n3, n4, n5⟩ := combCount_facts c hc
  refine WP.seq (WP.mono_syms (rbxCmp_ok s (combCount c) 260 (by omega_arith) (by decide) h.counter)
    fun a ⟨_, acf, ag, am', ar, aw⟩ asy => ?_)
  have ka : Keeps [] s a := ⟨fun r _ => by rw [ag], am', ar, aw⟩
  obtain am := ka.2.1
  obtain ac : a.gpr .rbx = BitVec.ofNat 64 (combCount c) := (ka.1 _ (by decide)).trans h.counter
  obtain hsa : Scratch a base := h.scratch.of_keeps ka (by decide)
  obtain kas : PowersKeep base 56 7368 s a := PowersKeep.of_keeps ka (by decide)
  -- The doubling, before a round's first comb.
  obtain hite : WP isa (.ite .ae (.seq (.block [.alu .sub .rbx (.imm 261)]) ((Point64.bodies fld).dbl true)) (.block [])) a fun b =>
      Scratch b base ∧ b.gpr .rbx = BitVec.ofNat 64 (combPos c) ∧ env b.mem base 16 = Spec.Ed25519.d ∧
      (∀ q < 256, b.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)) ∧
      Rep (point (env b.mem base) 0 1 2 3)
        ((if c % 13 = 0 then 2 * combVal S c else combVal S c) • baseAff) ∧
      PowersKeep base 56 7368 a b := by
    refine WP.ite (decide (c % 13 = 0)) (by
      simp only [eval, acf, Option.map_some, ← decide_not, Nat.not_lt, n2]) (fun hy => ?_) (fun hn => ?_)
    · have h0 : c % 13 = 0 := of_decide_eq_true hy
      refine WP.seq (WP.mono (rbxSub_ok a (k := 261) (by omega_arith) (n3 h0).1 ac) fun a' ⟨a'c, ka'⟩ => ?_)
      have hsa' : Scratch a' base := hsa.of_keeps ka' (by decide)
      replace am : a'.mem = s.mem := ka'.2.1.trans am
      refine WP.mono (dblBody_ok (fld := fld) (a := combVal S c • baseAff) hsa' (by rw [am]; exact h.value))
        fun b ⟨br, bh, bk⟩ => ?_
      refine ⟨bk.scratch hsa', (bk.gpr _ (by decide) (by decide)).trans (by rw [a'c, (n3 h0).2]),
        by rw [bh 16 (by decide), am]; exact h.d,
        fun q hq => by
          rw [bk.mem _ (by rw [bits_far hq]; omega_arith), am]
          exact h.bits q hq, ?_,
        (PowersKeep.of_keeps ka' (by decide)).trans
          (⟨fun r _ hs hc' => bk.gpr r hs hc', bk.rd, bk.wr, TableFrame.workspace bk.mem⟩ :
            PowersKeep base 56 7368 a' b)⟩
      simp only [h0, ↓reduceIte]
      rw [mul_smul, ofNat_zsmul]
      exact br
    · have h0 : c % 13 ≠ 0 := of_decide_eq_false hn
      refine WP.block_nil ⟨hsa, by rw [ac, combCount, ite_eq_right h0], by rw [am]; exact h.d,
        fun q hq => by rw [am]; exact h.bits q hq, by simp only [h0, ↓reduceIte]; rw [am]; exact h.value,
        PowersKeep.refl _ _ _ _⟩
  refine WP.seq (WP.mono_syms hite fun b ⟨hsb, bc, bd, bbits, bv, kb⟩ bsy => ?_)
  obtain tb : CombTbl b T := h.tbl.keep hfar (kas.trans kb) (by rw [bsy, asy])
  refine WP.seq (WP.mono_syms (combAdd_ok (fld := fld) hsel hsb bc bd bbits bv tb hfar hc hS)
    fun v ⟨hsv, vc, vd, vbits, vv, kv, tv⟩ vsy => ?_)
  -- The counter.
  refine WP.mono_syms (rbxNext_ok v (k := 260) (by have := combPos_lt hc; omega_arith) (by decide) vc)
    fun t ⟨tc, tz, kt⟩ tsy => ⟨by rw [tz]; simp only [n5], ?_⟩
  obtain kvt : PowersKeep base 56 7368 v t := PowersKeep.of_keeps kt (by decide)
  refine ⟨by omega_arith, hsv.of_keeps kt (by decide), by rw [tc, n4], by rw [kt.2.1]; exact vd,
    fun x hx => by rw [kt.2.1]; exact vbits x hx, by rw [kt.2.1]; exact vv,
    h.keep.trans (((kas.trans kb).trans kv).trans kvt), tv.keep hfar kvt tsy⟩

/-! ## The loop -/

theorem combStartCount_ok (s : State) : WP isa (.block [.mov32 .rbx (.imm 264)]) s fun t =>
    t.gpr .rbx = BitVec.ofNat 64 (combCount 0) ∧ Keeps [.rbx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, State.setReg32,
    RegUpd.gpr_setReg, ite_true, Option.map_some, Option.some.injEq, exists_eq_left']
  exact ⟨rfl, fun r hr => ite_eq_right (by simpa using hr), rfl, rfl, rfl⟩

/-- `combMultiply` with the selection `sel`, its doublings' calls inlined. -/
theorem combMultiplyWith_ok {sel : List Instr} (hsel : SelOk sel) {s : State} {base T : Addr}
    (hs : Scratch s base) {S : Nat}
    (hS : S < 2 ^ (16 * 16)) (hd : env s.mem base 16 = Spec.Ed25519.d)
    (hb : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2))
    (ht : CombTbl s T) (hfar : TblFar base T) :
    WP isa (combMultiply fld sel (Point64.bodies fld)) s fun t =>
      Rep (point (env t.mem base) 0 1 2 3) (S • baseAff) ∧ PowersKeep base 56 7368 s t := by
  have hS' : S < 2 ^ 256 := hS
  rw [combMultiply]
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono_syms (fieldCodeWide_ok (fld := fld) hs (constPointOps combStart)) fun a ⟨ka, va⟩ asy => ?_
  refine WP.mono_syms (combStartCount_ok a) fun b ⟨bc, kb⟩ bsy => ?_
  obtain init : CombInv s base T S 0 b := by
    refine ⟨by decide, (hs.of_keep ka).of_keeps kb (by decide), bc, ?_, fun q hq => ?_, ?_,
      (PowersKeep.of_keep ka).trans (PowersKeep.of_keeps kb (by decide)),
      ht.keep hfar ((PowersKeep.of_keep ka).trans (PowersKeep.of_keeps kb (by decide))) (by rw [bsy, asy])⟩
    · rw [kb.2.1, va, ← hd]; rfl
    · rw [kb.2.1, ka.mem _ (by rw [bits_far hq]; omega_arith)]; exact hb q hq
    · rw [kb.2.1, va, constPoint_eval]; exact combStart_ok
  apply WP.loop (fun n t => CombInv s base T S (52 - n) t ∧ 0 < n ∧ n ≤ 52) (n := 52)
  · intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_arith⟩
    refine WP.mono (combStep_ok (fld := fld) hsel ht hfar (by omega_arith) hS') fun u ⟨uz, hu⟩ => ?_
    by_cases hk : k = 0
    · subst hk
      refine Or.inl ⟨by simp only [eval, uz, show 52 - (0 + 1) + 1 = 52 from rfl, decide_true,
        Option.map_some, Bool.not_true], ?_, hu.keep⟩
      have hv := hu.value
      rw [show 52 - (0 + 1) + 1 = 52 from rfl, combVal_sum hS', natCast_zsmul] at hv
      exact hv
    · refine Or.inr ⟨by simp only [eval, uz, show ¬ (52 - (k + 1) + 1 = 52) by omega_arith, decide_false,
        Option.map_some, Bool.not_false], k, by omega_arith, ?_, by omega_arith, by omega_arith⟩
      rw [show 52 - k = 52 - (k + 1) + 1 by omega_arith]; exact hu
  · exact ⟨init, by decide, by decide⟩

theorem combMultiply_ok {s : State} {base T : Addr} (hs : Scratch s base) {S : Nat}
    (hS : S < 2 ^ (16 * 16)) (hd : env s.mem base 16 = Spec.Ed25519.d)
    (hb : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2))
    (ht : CombTbl s T) (hfar : TblFar base T) :
    WP isa (combMultiply fld combSelect (Point64.bodies fld)) s fun t =>
      Rep (point (env t.mem base) 0 1 2 3) (S • baseAff) ∧ PowersKeep base 56 7368 s t :=
  combMultiplyWith_ok combSelect_sel hs hS hd hb ht hfar

end VG.Proof.Ed25519.X86_64
