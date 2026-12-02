module

public import VerifiedGarbage.Impl.Ed25519.AArch64.Power
public import VerifiedGarbage.Proof.Ed25519.AArch64.Pairs
public import VerifiedGarbage.Proof.Ed25519.RootPower
public import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-! Merged from `Proof.Ed25519.AArch64.PowerEnv`. -/

@[expose] public section

section
/-! Compositional field exponentiation and fixed-count squaring loops. -/
namespace VG.Proof.Ed25519.AArch64
open VG.Proof.Ed25519.AArch64.Pairs (loadPairs_ok storePairs_ok)
variable {large : Bool}

open VG VG.AArch64 VG.Impl.Ed25519.AArch64
open VG.Proof.X25519 (sqn)

def opMul (o a b : Slot) (e : Env) : Env := Fun.update e o (e a * e b)

/-- What the inversion keeps: the registers but `clob` and `x19`, the regions,
and the memory outside `[512, 640)`. -/
structure IKeep (base : Addr) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob → r ≠ .x19 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  mem : Outside base 512 128 s.mem s'.mem

theorem IKeep.trans {base : Addr} {s₁ s₂ s₃ : State} (h₁ : IKeep base s₁ s₂)
    (h₂ : IKeep base s₂ s₃) : IKeep base s₁ s₃ :=
  ⟨fun r hr hb => (h₂.gpr r hr hb).trans (h₁.gpr r hr hb), h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.sp.trans h₁.sp,
    h₁.mem.trans h₂.mem⟩

theorem IKeep.scr {base : Addr} {s s' : State} (h : IKeep base s s') (hs : Scr s base large) :
    Scr s' base large :=
  ⟨(h.gpr _ (by decide) (by decide)).trans hs.x0, h.wr ▸ hs.wr, hs.nowrap⟩

/-- `c` changes the slots by `f`, and keeps everything else (`IKeep`). -/
def ISpec (base : Addr) (c : Prog isa) (f : Env → Env) : Prop :=
  ∀ s, Scr s base large → WP isa c s fun s' => IKeep base s s' ∧ env s'.mem base = f (env s.mem base)

theorem ISpec.seq {base : Addr} {c₁ c₂ : Prog isa} {f g : Env → Env} (h₁ : ISpec (large := large) base c₁ f)
    (h₂ : ISpec (large := large) base c₂ g) : ISpec (large := large) base (.seq c₁ c₂) fun e => g (f e) := fun s hs =>
  WP.seq (WP.mono (h₁ s hs) fun _ ⟨k₁, e₁⟩ =>
    WP.mono (h₂ _ (k₁.scr hs)) fun _ ⟨k₂, e₂⟩ => ⟨k₁.trans k₂, by rw [e₂, e₁]⟩)

theorem ISpec.append {base : Addr} {l₁ l₂ : List Instr} {f g : Env → Env}
    (h₁ : ISpec (large := large) base (.block l₁) f) (h₂ : ISpec (large := large) base (.block l₂) g) :
    ISpec (large := large) base (.block (l₁ ++ l₂)) fun e => g (f e) := fun s hs => by
  rw [WP.block_append_iff]
  exact WP.mono (h₁ s hs) fun _ ⟨k₁, e₁⟩ =>
    WP.mono (h₂ _ (k₁.scr hs)) fun _ ⟨k₂, e₂⟩ => ⟨k₁.trans k₂, by rw [e₂, e₁]⟩

/-- A slot of the inversion's: 14 to 17. -/
abbrev ISlot (o : Slot) : Prop := 14 ≤ o.val ∧ o.val < 18

/-! ## Runs of squarings -/

theorem decX19_ok {s : State} {k : Nat} (hb : s.gpr .x19 = BitVec.ofNat 64 (k + 1)) :
    WP isa (.block [.subImm .x .x19 .x19 1]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 k ∧ Keeps [.x19] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    show (1 : Nat) < 4096 from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, hb, BitVec.ofNat_add, BitVec.add_sub_cancel]
  · exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr)

theorem counter_nonzero {k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k != 0) = decide (k ≠ 0) := by
  by_cases h : k = 0
  · subst k; rfl
  · rw [decide_eq_true h]
    apply bne_iff_ne.mpr
    intro he
    have he' := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, show (0 : BitVec 64).toNat = 0 from rfl] at he'
    exact h he'

/-! ## The product and the squarings, in registers -/

open VG.AArch64.CallLink (Leaf)
open Word64 VG.Proof.X25519

/-- The element of the words x4–x7, and of x12–x15. -/
abbrev lo (s : State) : Nat := val4 (s.gpr .x4) (s.gpr .x5) (s.gpr .x6) (s.gpr .x7)
abbrev mid (s : State) : Nat := val4 (s.gpr .x12) (s.gpr .x13) (s.gpr .x14) (s.gpr .x15)

theorem keeps_callEntry {rs : List Reg} {s t : State} (h : Keeps rs s.callEntry t)
    (h16 : .x16 ∈ rs) (h17 : .x17 ∈ rs) (h30 : .x30 ∈ rs) : Keeps rs s t := by
  refine ⟨fun r hr => ?_, h.mem, h.rd, h.wr, h.sp⟩
  rw [h.gpr r hr, State.callEntry_gpr _ (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨by rintro rfl; exact hr h16, by rintro rfl; exact hr h17, by rintro rfl; exact hr h30⟩)]

theorem mulFn_leaf : Leaf [] mulFn := by constructor <;> decide +kernel
theorem sqrnFn_leaf : Leaf [] sqrnFn := by constructor <;> decide +kernel

/-- **A call of `vg_gf25519_r64_mul`.** -/
theorem mulCall_ok (s : State) :
    WP isa mulCall s fun t =>
      toFe (lo t) = toFe (val4 (s.gpr .x3) (s.gpr .x11) (s.gpr .x20) (s.gpr .x24) * mid s) ∧
      lo t < 2 ^ 255 + 2 ^ 135 ∧ Keeps (.x30 :: clob) s t := by
  refine WP.mono (VG.AArch64.CallLink.WP.callLeaf mulFn_leaf (Q := fun t =>
      toFe (lo t) = toFe (val4 (s.gpr .x3) (s.gpr .x11) (s.gpr .x20) (s.gpr .x24) * mid s) ∧
      lo t < 2 ^ 255 + 2 ^ 135 ∧ Keeps (.x30 :: clob) s.callEntry t) ?_)
    fun t ⟨⟨h1, h2, h3⟩, _⟩ => ⟨h1, h2, keeps_callEntry h3 (by decide) (by decide) (by decide)⟩
  rw [mulFn, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zeroReg_ok _ .x10) fun a ⟨hz, ka⟩ => ?_
  obtain e : ∀ r ∈ [Reg.x3, .x11, .x20, .x24, .x12, .x13, .x14, .x15], a.gpr r = s.gpr r := fun r hr => by
    rw [ka.gpr r (by revert hr; revert r; decide), State.callEntry_gpr _ (by revert hr; revert r; decide)]
  rw [WP.block_append_iff]
  refine WP.mono (mulRegs_ok hz (B := mid s) (by
    rw [e .x12 (by decide), e .x13 (by decide), e .x14 (by decide), e .x15 (by decide)])) fun b ⟨eb, kb⟩ => ?_
  refine WP.mono (reduceWide_ok b ((kb.gpr _ (by decide)).trans hz)) fun t ⟨et, _, kt, bt⟩ => ?_
  refine ⟨?_, bt, (ka.mono (by decide)).trans ((kb.mono (by decide)).trans (kt.mono (by decide)))⟩
  rw [et, eb, e .x3 (by decide), e .x11 (by decide), e .x20 (by decide), e .x24 (by decide)]

theorem movs_ok (s : State) :
    WP isa (.block [mov .x12 .x4, mov .x13 .x5, mov .x14 .x6, mov .x15 .x7]) s fun t =>
      mid t = lo s ∧ lo t = lo s ∧ Keeps [.x12, .x13, .x14, .x15] s t := by
  apply WP.of_runBlock
  simp only [mid, lo, mov, runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    show (0 : Nat) < 4096 from by decide, ite_true, BitVec.add_zero, RegUpd.gpr_write, BitVec.setWidth_eq,
    ite_false, reduceCtorEq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  simp only [RegUpd.gpr_write, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, ite_false]

/-- The squarings left, `x19 = m`, of `n`. -/
theorem sqrLoop_ok {s₀ : State} (x : Spec.X25519.Fe) (n : Nat) (hn : n < 2 ^ 32) :
    ∀ m s, 1 ≤ m → m ≤ n → Keeps (.x19 :: clob) s₀ s → s.gpr .x10 = 0 → s.gpr .x19 = BitVec.ofNat 64 m →
      toFe (mid s) = sqn x (n - m) →
      WP isa (.loop (.block sqrBody) (.nonzero .x .x19)) s fun t =>
        toFe (lo t) = sqn x n ∧ mid t = lo t ∧ Keeps (.x19 :: clob) s₀ t := by
  intro m s h1 h2 hk hz hb he
  refine WP.loop (M := isa) (Inv := fun m (s : State) => 1 ≤ m ∧ m ≤ n ∧ Keeps (.x19 :: clob) s₀ s ∧
    s.gpr .x10 = 0 ∧ s.gpr .x19 = BitVec.ofNat 64 m ∧ toFe (mid s) = sqn x (n - m)) ?_ m s ⟨h1, h2, hk, hz, hb, he⟩
  intro m s ⟨h1, h2, hk, hz, hb, he⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_using [h1]⟩
  rw [show sqrBody = sqrRegs ++ (reduceWide ++ (([mov .x12 .x4, mov .x13 .x5, mov .x14 .x6, mov .x15 .x7] : List Instr) ++
    ([.subImm .x .x19 .x19 1] : List Instr))) by simp only [sqrBody, List.append_assoc, List.cons_append, List.nil_append],
    WP.block_append_iff]
  refine WP.mono (sqrRegs_ok s hz) fun a ⟨ea, ka⟩ => ?_
  have za : a.gpr .x10 = 0 := (ka.gpr _ (by decide)).trans hz
  rw [WP.block_append_iff]
  refine WP.mono (reduceWide_ok a za) fun b ⟨eb, zb, kb, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movs_ok b) fun c ⟨mc, lc, kc⟩ => ?_
  refine WP.mono (decX19_ok (k := m) (by
    rw [kc.gpr _ (by decide), kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun t ⟨ct, kt⟩ => ?_
  have lt' : lo t = lo b := by
    rw [← lc]; simp only [lo, kt.gpr .x4 (by decide), kt.gpr .x5 (by decide), kt.gpr .x6 (by decide), kt.gpr .x7 (by decide)]
  have mt : mid t = lo b := by
    rw [← mc]; simp only [mid, kt.gpr .x12 (by decide), kt.gpr .x13 (by decide), kt.gpr .x14 (by decide), kt.gpr .x15 (by decide)]
  have k : Keeps (.x19 :: clob) s₀ t := hk.trans ((ka.mono (by decide)).trans ((kb.mono (by decide)).trans
    ((kc.mono (by decide)).trans (kt.mono (by decide)))))
  have v : toFe (lo b) = sqn x (n - m) := by
    rw [eb, ea, toFe_mul rfl, he, show n - m = (n - (m + 1)) + 1 by omega_using [h2]]
    rfl
  simp only [eval, read_x, ct, counter_nonzero (by omega_using [hn, h2] : m < 2 ^ 64)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inl ⟨rfl, by rw [lt', v, Nat.sub_zero], by rw [mt, lt'], k⟩
  · exact .inr ⟨by simp only [decide_eq_true (by omega_using [hm] : m ≠ 0)], m, by omega_using [],
      by omega_using [hm], by omega_using [h2], k,
      by rw [kt.gpr _ (by decide), kc.gpr _ (by decide)]; exact zb, rfl, by rw [mt, v]⟩

/-- **A call of `vg_gf25519_r64_sqrn`.** -/
theorem sqrnCall_ok {s : State} {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 32) (h19 : s.gpr .x19 = BitVec.ofNat 64 n) :
    WP isa sqrnCall s fun t =>
      toFe (lo t) = sqn (toFe (mid s)) n ∧ mid t = lo t ∧ Keeps (.x19 :: .x30 :: clob) s t := by
  refine WP.mono (VG.AArch64.CallLink.WP.callLeaf sqrnFn_leaf (Q := fun t =>
      toFe (lo t) = sqn (toFe (mid s)) n ∧ mid t = lo t ∧ Keeps (.x19 :: .x30 :: clob) s.callEntry t) ?_)
    fun t ⟨⟨h1, h2, h3⟩, _⟩ => ⟨h1, h2, keeps_callEntry h3 (by decide) (by decide) (by decide)⟩
  rw [sqrnFn]
  refine WP.seq (WP.mono (zeroReg_ok _ .x10) fun a ⟨hz, ka⟩ => ?_)
  obtain e : ∀ r ∈ [Reg.x19, .x12, .x13, .x14, .x15], a.gpr r = s.gpr r := fun r hr => by
    rw [ka.gpr r (by revert hr; revert r; decide), State.callEntry_gpr _ (by revert hr; revert r; decide)]
  refine WP.mono (sqrLoop_ok (s₀ := s.callEntry) (toFe (mid s)) n hn n a h1 (Nat.le_refl _) (ka.mono (by decide)) hz
    ((e .x19 (by decide)).trans h19) (by
      rw [Nat.sub_self]
      simp only [mid, e .x12 (by decide), e .x13 (by decide), e .x14 (by decide), e .x15 (by decide)]
      rfl)) fun t ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono (by decide)⟩

/-! ## What a call keeps -/

/-- `IKeep`, but for the return address. -/
structure LKeep (base : Addr) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob → r ≠ .x19 → r ≠ .x30 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  mem : Outside base 512 128 s.mem s'.mem

theorem LKeep.trans {base : Addr} {s₁ s₂ s₃ : State} (h₁ : LKeep base s₁ s₂)
    (h₂ : LKeep base s₂ s₃) : LKeep base s₁ s₃ :=
  ⟨fun r hr hb h30 => (h₂.gpr r hr hb h30).trans (h₁.gpr r hr hb h30), h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr,
    h₂.sp.trans h₁.sp, h₁.mem.trans h₂.mem⟩

theorem LKeep.scr {base : Addr} {s s' : State} (h : LKeep base s s') (hs : Scr s base large) :
    Scr s' base large :=
  ⟨(h.gpr _ (by decide) (by decide) (by decide)).trans hs.x0, h.wr ▸ hs.wr, hs.nowrap⟩

theorem LKeep.of_keeps {base : Addr} {rs : List Reg} {s t : State} (h : Keeps rs s t)
    (hr : ∀ r ∈ rs, r ∈ .x19 :: .x30 :: clob) : LKeep base s t :=
  ⟨fun r h1 h19 h30 => h.gpr r fun hm => by
      have := hr r hm
      simp only [List.mem_cons] at this
      rcases this with h | h | h
      exacts [h19 h, h30 h, h1 h], h.rd, h.wr, h.sp, by rw [h.mem]; exact Outside.refl _ _ _ _⟩

/-- `c` changes the slots by `f`, and keeps everything else (`LKeep`). -/
def LSpec (base : Addr) (c : Prog isa) (f : Env → Env) : Prop :=
  ∀ s, Scr s base large → WP isa c s fun s' => LKeep base s s' ∧ env s'.mem base = f (env s.mem base)

theorem LSpec.seq {base : Addr} {c₁ c₂ : Prog isa} {f g : Env → Env} (h₁ : LSpec (large := large) base c₁ f)
    (h₂ : LSpec (large := large) base c₂ g) : LSpec (large := large) base (.seq c₁ c₂) fun e => g (f e) := fun s hs =>
  WP.seq (WP.mono (h₁ s hs) fun _ ⟨k₁, e₁⟩ =>
    WP.mono (h₂ _ (k₁.scr hs)) fun _ ⟨k₂, e₂⟩ => ⟨k₁.trans k₂, by rw [e₂, e₁]⟩)

/-- Code whose calls change the return address, with it kept in a lane of `v31`. -/
theorem linked_spec (base : Addr) {p : Prog isa} {f : Env → Env} (h : LSpec (large := large) base p f)
    (hv : ∀ i ∈ instrs p, vclobbers i .v31 = false) : ISpec (large := large) base (linked p) f := by
  intro s hs
  unfold linked
  rw [WP.seq_iff]
  refine WP.mono (insOf_ok [(.x30, .v31, 0)] s (by decide) (by decide))
    fun s₁ ⟨g₁, m₁, r₁, w₁, sp₁, l₁, _⟩ => ?_
  rw [WP.seq_iff]
  obtain ⟨tr, t, he, hk, hev⟩ := h s₁ ⟨by rw [g₁]; exact hs.x0, by rw [w₁]; exact hs.wr, hs.nowrap⟩
  refine ⟨tr, t, he, ?_⟩
  refine WP.mono (umovOf_ok [(.x30, .v31, 0)] t (by decide) (by decide))
    fun u ⟨um, ur, uw, usp, uls, uoth⟩ => ?_
  refine ⟨⟨fun r hr h19 => ?_, by rw [ur, hk.rd, r₁], by rw [uw, hk.wr, w₁], by rw [usp, hk.sp, sp₁],
    by rw [um, ← m₁]; exact hk.mem⟩, by rw [um, hev, m₁]⟩
  by_cases h30 : r = .x30
  · rw [h30, uls _ List.mem_cons_self, ← l₁ _ List.mem_cons_self]
    exact congrArg (BitVec.extractLsb' (64 * 0) 64) (Exec.vec hv he)
  · rw [uoth r (by simpa using h30), hk.gpr r hr h19 h30, g₁]

/-- A slot becomes another one squared `n` times. -/
def opSqn (o a : Slot) (n : Nat) (e : Env) : Env := Fun.update e o (sqn (e a) n)

/-- A slot becomes another one squared `n` times, and multiplied by a third. -/
def opSqrMul (o a b : Slot) (n : Nat) (e : Env) : Env := Fun.update e o (e b * sqn (e a) n)

theorem loadE_ok {s : State} {base : Addr} (hs : Scr s base large) {o : Nat} (ho : FieldRange o large)
    {a b c d : Reg} (hd : ([a, b, c, d, .x0] : List Reg).Nodup) :
    WP isa (.block (loadE o a b c d)) s fun t =>
      t.gpr a = word s.mem base o ∧ t.gpr b = word s.mem base (o + 8) ∧
      t.gpr c = word s.mem base (o + 16) ∧ t.gpr d = word s.mem base (o + 24) ∧
      Keeps [a, b, c, d] s t := by
  unfold loadE
  split
  · next h => exact loadPairs_ok hs ho.1 h hd
  · exact loads_ok hs ho hd

theorem storeE_ok {s : State} {base : Addr} (hs : Scr s base large) {o : Nat} (ho : FieldRange o large)
    (a b c d : Reg) :
    WP isa (.block (storeE o a b c d)) s fun s' =>
      s' = { s with mem := st4 s.mem base o (s.gpr a) (s.gpr b) (s.gpr c) (s.gpr d) } := by
  unfold storeE
  split
  · next h => exact storePairs_ok hs ho.1 h a b c d
  · exact stores_ok hs ho a b c d

/-- The words x4–x7, stored. -/
theorem storeLo {s₀ s : State} {base : Addr} (hs₀ : Scr s₀ base large) (o : Slot) (ho : ISlot o) (k : LKeep base s₀ s)
    (hm : s.mem = s₀.mem) :
    WP isa (.block (storeE (offset o) .x4 .x5 .x6 .x7)) s fun t => LKeep base s₀ t ∧
      env t.mem base = Fun.update (env s₀.mem base) o (toFe (lo s)) := by
  have _hcap := workSize_le large
  have r := slot_rangeWith (large := large) o
  refine WP.mono (storeE_ok (k.scr hs₀) r _ _ _ _) fun t ht => ?_
  subst ht
  have hr := r.2
  have hout : Outside base (offset o) 32 s₀.mem (st4 s.mem base (offset o) (s.gpr .x4) (s.gpr .x5) (s.gpr .x6) (s.gpr .x7)) := by
    rw [← hm]; exact st4_outside _ _ (by omega_using [hr, _hcap]) _ _ _ _
  refine ⟨⟨k.gpr, k.rd, k.wr, k.sp, hout.mono (by simp only [offset]; omega) (by simp only [offset]; omega)⟩, ?_⟩
  rw [env_update o hout]
  simp only [F]
  rw [fe_st4 _ _ (by omega_using [hr, _hcap])]

theorem movzX19_ok (s : State) {n : Nat} (hn : n < 2 ^ 16) :
    WP isa (.block [.movz .w .x19 (BitVec.ofNat 16 n) 0]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 n ∧ Keeps [.x19] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec,
    show 16 * 0 < Size.w.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [RegUpd.gpr_write_self]
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Size.bits]
    omega_using [hn]
  · exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hq)

theorem sqrTo_ok {s : State} {base : Addr} (hs : Scr s base large) (a : Slot) {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 16) :
    WP isa (sqrTo (offset a) n) s fun t =>
      toFe (lo t) = sqn (env s.mem base a) n ∧ mid t = lo t ∧ LKeep base s t ∧ t.mem = s.mem := by
  rw [sqrTo, WP.seq_iff, WP.block_append_iff]
  refine WP.mono (loadE_ok hs (slot_rangeWith (large := large) a) (by decide)) fun b ⟨b0, b1, b2, b3, kb⟩ => ?_
  refine WP.mono (movzX19_ok b hn) fun c ⟨c19, kc⟩ => ?_
  refine WP.mono (sqrnCall_ok h1 (by omega_using [hn]) c19) fun t ⟨et, mt, kt⟩ => ⟨?_, mt, ?_, ?_⟩
  · rw [et]
    simp only [mid, kc.gpr .x12 (by decide), kc.gpr .x13 (by decide), kc.gpr .x14 (by decide), kc.gpr .x15 (by decide),
      b0, b1, b2, b3]
    rfl
  · exact (LKeep.of_keeps kb (by decide)).trans ((LKeep.of_keeps kc (by decide)).trans (LKeep.of_keeps kt (by decide)))
  · rw [kt.mem, kc.mem, kb.mem]

/-- `Op`, but for the return address. -/
structure OpL (base : Addr) (o : Nat) (s t : State) : Prop where
  gpr : ∀ r, r ∉ clob → r ≠ .x30 → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  mem : Outside base o 32 s.mem t.mem

/-- `[o] := [a] (x12–x15)`, for any slots. -/
theorem mulTo_op {s : State} {base : Addr} (hs : Scr s base large) (o a : Slot) :
    WP isa (mulTo (offset o) (offset a)) s fun t => OpL base (offset o) s t ∧
      env t.mem base = Fun.update (env s.mem base) o (env s.mem base a * toFe (mid s)) ∧
      fe t.mem base (offset o) < 2 ^ 255 + 2 ^ 135 := by
  have _hcap := workSize_le large
  have r := slot_rangeWith (large := large) o
  have hr := r.2
  rw [mulTo, WP.seq_iff]
  refine WP.mono (loadE_ok hs (slot_rangeWith (large := large) a) (by decide)) fun b ⟨b0, b1, b2, b3, kb⟩ => ?_
  rw [WP.seq_iff]
  refine WP.mono (mulCall_ok b) fun c ⟨ec, bc, kc⟩ => ?_
  have k : Keeps (.x30 :: clob) s c := (kb.mono (by decide)).trans kc
  refine WP.mono (storeE_ok (hs.of_keeps k (by decide)) r _ _ _ _) fun t ht => ?_
  subst ht
  have hout : Outside base (offset o) 32 s.mem (st4 c.mem base (offset o) (c.gpr .x4) (c.gpr .x5) (c.gpr .x6) (c.gpr .x7)) := by
    rw [← k.mem]; exact st4_outside _ _ (by omega_using [hr, _hcap]) _ _ _ _
  refine ⟨⟨fun r h1 h2 => k.gpr r (by simp only [List.mem_cons, not_or]; exact ⟨h2, h1⟩), k.rd, k.wr, k.sp, hout⟩, ?_, ?_⟩
  · rw [env_update o hout]
    simp only [F]
    rw [fe_st4 _ _ (by omega_using [hr, _hcap]), ec, b0, b1, b2, b3, toFe_mul rfl]
    simp only [mid, kb.gpr .x12 (by decide), kb.gpr .x13 (by decide), kb.gpr .x14 (by decide), kb.gpr .x15 (by decide)]
    rfl
  · rw [fe_st4 _ _ (by omega_using [hr, _hcap])]
    exact bc

/-- `[o] := [a] [b]`, for any slots. -/
theorem mulC_op {s : State} {base : Addr} (hs : Scr s base large) (o a b : Slot) :
    WP isa (mulC (offset o) (offset a) (offset b)) s fun t => OpL base (offset o) s t ∧
      env t.mem base = Fun.update (env s.mem base) o (env s.mem base a * env s.mem base b) ∧
      fe t.mem base (offset o) < 2 ^ 255 + 2 ^ 135 := by
  rw [mulC, WP.seq_iff]
  refine WP.mono (loadE_ok hs (slot_rangeWith (large := large) b) (by decide)) fun c ⟨c0, c1, c2, c3, kc⟩ => ?_
  refine WP.mono (mulTo_op (hs.of_keeps kc (by decide)) o a) fun t ⟨k, e, h⟩ => ⟨⟨fun r h1 h2 => ?_,
    k.rd.trans kc.rd, k.wr.trans kc.wr, k.sp.trans kc.sp, by rw [← kc.mem]; exact k.mem⟩, ?_, h⟩
  · rw [k.gpr r h1 h2, kc.gpr r (fun h => h1 ((show ∀ q ∈ [Reg.x12, .x13, .x14, .x15], q ∈ clob by decide) r h))]
  · rw [e, kc.mem]
    simp only [mid, c0, c1, c2, c3]
    rfl

theorem OpL.lkeep {base : Addr} {o : Slot} (ho : ISlot o) {s t : State} (h : OpL base (offset o) s t) : LKeep base s t :=
  ⟨fun r h1 _ h30 => h.gpr r h1 h30, h.rd, h.wr, h.sp, h.mem.mono (by simp only [offset]; omega) (by simp only [offset]; omega)⟩

theorem mulTo_ok {s : State} {base : Addr} (hs : Scr s base large) (o a : Slot) (ho : ISlot o) :
    WP isa (mulTo (offset o) (offset a)) s fun t => LKeep base s t ∧
      env t.mem base = Fun.update (env s.mem base) o (env s.mem base a * toFe (mid s)) :=
  WP.mono (mulTo_op hs o a) fun _ ⟨k, e, _⟩ => ⟨k.lkeep ho, e⟩

theorem sqrN_spec (base : Addr) (o a : Slot) (ho : ISlot o) (n : Nat) (h1 : 1 ≤ n) (hn : n < 2 ^ 16) :
    LSpec (large := large) base (sqrN (offset o) (offset a) n) (opSqn o a n) := fun s hs => by
  rw [sqrN, WP.seq_iff]
  refine WP.mono (sqrTo_ok hs a h1 hn) fun b ⟨eb, _, kb, mb⟩ => ?_
  refine WP.mono (storeLo hs o ho kb mb) fun t ⟨k, e⟩ => ⟨k, ?_⟩
  rw [e, eb]
  rfl

theorem sqrMul_spec (base : Addr) (o a b : Slot) (ho : ISlot o) (n : Nat) (h1 : 1 ≤ n) (hn : n < 2 ^ 16) :
    LSpec (large := large) base (sqrMul (offset o) (offset a) n (offset b)) (opSqrMul o a b n) := fun s hs => by
  rw [sqrMul, WP.seq_iff]
  refine WP.mono (sqrTo_ok hs a h1 hn) fun c ⟨ec, mc, kc, hc⟩ => ?_
  refine WP.mono (mulTo_ok (kc.scr hs) o b ho) fun t ⟨k, e⟩ => ⟨kc.trans k, ?_⟩
  rw [e, mc, ec, hc]
  rfl

theorem mulC_spec (base : Addr) (o a b : Slot) (ho : ISlot o) :
    LSpec (large := large) base (mulC (offset o) (offset a) (offset b)) (opMul o a b) := fun _ hs =>
  WP.mono (mulC_op hs o a b) fun _ ⟨k, e, _⟩ => ⟨k.lkeep ho, e⟩

/-! ## Calls among the operations on the slots -/

/-- `Keep`, but for the return address. -/
structure KeepL (base : Addr) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob → r ≠ .x30 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  mem : Outside base 64 704 s.mem s'.mem

theorem KeepL.trans {base : Addr} {s t u : State} (h : KeepL base s t) (k : KeepL base t u) :
    KeepL base s u :=
  ⟨fun r hr h30 => (k.gpr r hr h30).trans (h.gpr r hr h30), k.rd.trans h.rd, k.wr.trans h.wr,
    k.sp.trans h.sp, h.mem.trans k.mem⟩

theorem KeepL.scr {base : Addr} {s t : State} (h : KeepL base s t) (hs : Scr s base large) : Scr t base large :=
  ⟨(h.gpr _ (by decide) (by decide)).trans hs.x0, h.wr ▸ hs.wr, hs.nowrap⟩

theorem OpL.keepL {base : Addr} {o : Slot} {s t : State} (h : OpL base (offset o) s t) : KeepL base s t :=
  ⟨h.gpr, h.rd, h.wr, h.sp, h.mem.mono (by simp only [offset]; omega_arith) (by simp only [offset]; omega_arith)⟩

/-- Code whose calls change the return address, with it kept in a lane of `v31` (`linked`). -/
theorem linked_ok {p : Prog isa} {s : State} {base : Addr} (hs : Scr s base large) {Q : Mem → Prop}
    (hv : ∀ i ∈ instrs p, vclobbers i .v31 = false)
    (h : ∀ s₁, Scr s₁ base large → s₁.mem = s.mem → WP isa p s₁ fun t => KeepL base s₁ t ∧ Q t.mem) :
    WP isa (linked p) s fun t => Keep base s t ∧ Q t.mem := by
  unfold linked
  rw [WP.seq_iff]
  refine WP.mono (insOf_ok [(.x30, .v31, 0)] s (by decide) (by decide))
    fun s₁ ⟨g₁, m₁, r₁, w₁, sp₁, l₁, _⟩ => ?_
  rw [WP.seq_iff]
  obtain ⟨tr, t, he, hk, hq⟩ := h s₁ ⟨by rw [g₁]; exact hs.x0, by rw [w₁]; exact hs.wr, hs.nowrap⟩ m₁
  refine ⟨tr, t, he, ?_⟩
  refine WP.mono (umovOf_ok [(.x30, .v31, 0)] t (by decide) (by decide))
    fun u ⟨um, ur, uw, usp, uls, uoth⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [ur, hk.rd, r₁], by rw [uw, hk.wr, w₁], by rw [usp, hk.sp, sp₁],
    by rw [um, ← m₁]; exact hk.mem⟩, by rw [um]; exact hq⟩
  by_cases h30 : r = .x30
  · rw [h30, uls _ List.mem_cons_self, ← l₁ _ List.mem_cons_self]
    exact congrArg (BitVec.extractLsb' (64 * 0) 64) (Exec.vec hv he)
  · rw [uoth r (by simpa using h30), hk.gpr r hr h30, g₁]

/-- One operation, its product or square a call, with the slots `C` known small, where the slots
`S` are. -/
theorem fieldOpP_ok {s : State} {base : Addr} (hs : Scr s base large) (op : FieldOp) {C S : Slot → Bool}
    (hCS : ∀ i, C i = true → S i = true) (hS : Small s.mem base S) :
    WP isa (op.prog C) s fun t => KeepL base s t ∧ env t.mem base = evalOp op (env s.mem base) ∧
      Small t.mem base (op.small S) := by
  have hm : ∀ o a b : Slot, WP isa (mulC (offset o) (offset a) (offset b)) s fun t => KeepL base s t ∧
      env t.mem base = Fun.update (env s.mem base) o (env s.mem base a * env s.mem base b) ∧
      Small t.mem base (fun i => if i = o then true else S i) := fun o a b =>
    WP.mono (mulC_op hs o a b) fun t ⟨k, e, r⟩ =>
      ⟨k.keepL, e, hS.update k.mem true fun _ => by omega_arith⟩
  have hc : ∀ op : FieldOp, WP isa (.block (op.codeS C)) s fun t => KeepL base s t ∧
      env t.mem base = evalOp op (env s.mem base) ∧ Small t.mem base (op.small S) := fun op =>
    WP.mono (fieldOpS_ok hs op hCS hS) fun t ⟨k, e, st, _⟩ =>
      ⟨⟨fun r h _ => k.gpr r h, k.rd, k.wr, k.sp, k.mem⟩, e, st⟩
  cases op with
  | mul o a b => exact hm o a b
  | sqr o a => exact hm o a a
  | copy o a => exact hc (.copy o a)
  | const o v => exact hc (.const o v)
  | add o a b => exact hc (.add o a b)
  | sub o a b => exact hc (.sub o a b)

theorem fieldCallsFrom_ok (ops : List FieldOp) {s : State} {base : Addr} (hs : Scr s base large)
    {C S : Slot → Bool} (hCS : ∀ i, C i = true → S i = true) (hS : Small s.mem base S) :
    WP isa (fieldCallsFrom C ops) s fun t =>
      KeepL base s t ∧ env t.mem base = evalOps ops (env s.mem base) := by
  induction ops generalizing s C S with
  | nil => exact WP.block_nil ⟨⟨fun _ _ _ => rfl, rfl, rfl, rfl, Outside.refl _ _ _ _⟩, rfl⟩
  | cons op ops ih =>
    refine WP.seq (WP.mono (fieldOpP_ok hs op hCS hS) fun t ⟨ht, et, st⟩ => ?_)
    exact WP.mono (ih (ht.scr hs) (small_mono op hCS) st) fun u ⟨hu, eu⟩ =>
      ⟨ht.trans hu, by rw [eu, et]; rfl⟩

/-- `fieldCalls`, as `fieldCode` (`fieldCode_ok`). -/
theorem fieldCalls_ok (ops : List FieldOp) {s : State} {base : Addr} (hs : Scr s base large)
    (hv : (fieldCallsFrom (fun _ => false) ops).allInstrs (fun i => !vclobbers i .v31) = true := by decide +kernel) :
    WP isa (fieldCalls ops) s fun t => Keep base s t ∧ env t.mem base = evalOps ops (env s.mem base) :=
  linked_ok hs (Q := fun m => env m base = evalOps ops (env s.mem base))
    (fun i hi => by
      have h := List.all_eq_true.mp (by rw [← Code.allInstrs_eq]; exact hv) i hi
      simpa using h)
    fun s₁ h m => WP.mono (fieldCallsFrom_ok ops h (C := fun _ => false) nofun (Small.none s₁.mem base))
      fun _ ⟨k, e⟩ => ⟨k, by rw [e, m]⟩

end VG.Proof.Ed25519.AArch64
end

/-! The shared addition chain computes inversion and square-root powers. -/
namespace VG.Proof.Ed25519.AArch64
variable {large : Bool}

open VG VG.AArch64 VG.Impl.Ed25519.AArch64

def power250Env (e : Env) : Env :=
  opSqrMul 15 16 15 50 (opSqrMul 16 16 16 100 (opSqrMul 16 15 15 50 (opSqrMul 15 16 15 10
    (opSqrMul 16 16 16 20 (opSqrMul 16 15 15 10 (opSqrMul 15 15 15 5 (opSqrMul 15 14 15 1
    (opMul 14 14 15 (opSqrMul 15 14 2 2 (opSqn 14 2 1 e))))))))))

theorem power250_spec (base : Addr) : LSpec (large := large) base power250 power250Env := by
  have _hcap := workSize_le large
  have _hmin := workSize_ge large
  have h : LSpec (large := large) base _ _ :=
    (sqrN_spec base 14 2 ⟨by decide, by decide⟩ 1 (by decide) (by decide)).seq <|
    (sqrMul_spec base 15 14 2 ⟨by decide, by decide⟩ 2 (by decide) (by decide)).seq <|
    (mulC_spec base 14 14 15 ⟨by decide, by decide⟩).seq <|
    (sqrMul_spec base 15 14 15 ⟨by decide, by decide⟩ 1 (by decide) (by decide)).seq <|
    (sqrMul_spec base 15 15 15 ⟨by decide, by decide⟩ 5 (by decide) (by decide)).seq <|
    (sqrMul_spec base 16 15 15 ⟨by decide, by decide⟩ 10 (by decide) (by decide)).seq <|
    (sqrMul_spec base 16 16 16 ⟨by decide, by decide⟩ 20 (by decide) (by decide)).seq <|
    (sqrMul_spec base 15 16 15 ⟨by decide, by decide⟩ 10 (by decide) (by decide)).seq <|
    (sqrMul_spec base 16 15 15 ⟨by decide, by decide⟩ 50 (by decide) (by decide)).seq <|
    (sqrMul_spec base 16 16 16 ⟨by decide, by decide⟩ 100 (by decide) (by decide)).seq <|
    (sqrMul_spec base 15 16 15 ⟨by decide, by decide⟩ 50 (by decide) (by decide))
  exact h

/-! ## `vg_gf25519_r64_pow250` as a function, and its calls -/

theorem powKept_lanes : ∀ k ∈ powKept, k.2.2 < 2 := by decide
theorem powKept_nodup_lanes : (powKept.map fun k => (k.2.1, k.2.2)).Nodup := by decide
theorem powKept_nodup : (powKept.map Prod.fst).Nodup := by decide

/-- `power250` writes no vector register. -/
theorem power250_noV : power250.allInstrs (fun i => vdstOf i == none) = true := by decide +kernel

theorem power250_vdst (r : VReg) : ∀ i ∈ instrs power250, vclobbers i r = false := fun i hi => by
  have h := List.all_eq_true.mp (by rw [← Code.allInstrs_eq]; exact power250_noV) i hi
  exact vclobbers_of_none (beq_iff_eq.mp h) r

/-- `powFn`: the slots as after `power250`, which writes only `[512, 640)` of the working
space, and every register outside `clob`, or kept in a lane, restored. -/
theorem powFn_ok {s : State} {base : Addr} (hs : Scr s base false) :
    WP isa powFn s fun u =>
      (∀ r, (r ∉ clob ∨ r ∈ powKept.map Prod.fst) → u.gpr r = s.gpr r) ∧ u.rd = s.rd ∧
        u.wr = s.wr ∧ u.sp = s.sp ∧ Outside base 512 128 s.mem u.mem ∧
        env u.mem base = power250Env (env s.mem base) := by
  unfold powFn
  rw [WP.seq_iff]
  refine WP.mono (insOf_ok powKept s powKept_lanes powKept_nodup_lanes)
    fun s₁ ⟨hg, hm, hr, hw, hsp, hls, _⟩ => ?_
  have hs₁ : Scr s₁ base false := ⟨by rw [hg]; exact hs.x0, by rw [hw]; exact hs.wr, hs.nowrap⟩
  rw [WP.seq_iff]
  obtain ⟨tb, t, he, hk, hev⟩ := power250_spec (large := false) base s₁ hs₁
  refine ⟨tb, t, he, ?_⟩
  have tl : ∀ k ∈ powKept, laneOf t k.2.1 k.2.2 = s.gpr k.1 := fun k hk' => by
    rw [laneOf, Exec.vec (power250_vdst _) he, ← laneOf, hls k hk']
  refine WP.mono (umovOf_ok powKept t powKept_lanes powKept_nodup)
    fun u ⟨um, ur, uw, usp, uls, uoth⟩ => ?_
  refine ⟨fun r hr' => ?_, by rw [ur, hk.rd, hr], by rw [uw, hk.wr, hw], by rw [usp, hk.sp, hsp],
    by rw [um, ← hm]; exact hk.mem, by rw [um, hev, hm]⟩
  by_cases hm' : r ∈ powKept.map Prod.fst
  · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hm'
    rw [uls k hk', tl k hk']
  · have h19 : r ≠ .x19 := fun h => hm' (by rw [h]; decide)
    have h30 : r ≠ .x30 := fun h => hm' (by rw [h]; decide)
    rw [uoth r hm', hk.gpr r (hr'.resolve_right hm') h19 h30, hg]

theorem powFn_keepsV : powFn.allInstrs keepsV = true := by decide +kernel

theorem powFn_v31 : ∀ i ∈ instrs powFn, vclobbers i .v31 = false := fun i hi => by
  have h := List.all_eq_true.mp (by rw [← Code.allInstrs_eq]; exact (by decide +kernel :
    powFn.allInstrs (fun i => !vclobbers i .v31) = true)) i hi
  simpa using h

/-- The callee-saved registers `powFn` restores. -/
theorem powFn_preserved : ∀ r ∈ preserved, r ∉ clob ∨ r ∈ powKept.map Prod.fst := by decide

/-- The contract of the call, from `powFn_ok`. -/
def powK (base : Addr) : Contract isa where
  pre t := t.rd = [] ∧ t.wr = [⟨base, 4096⟩] ∧ t.gpr .x0 = base ∧ base.toNat + 4096 ≤ 2 ^ 64
  post t t' := (∀ r, r ∉ clob → t'.gpr r = t.gpr r) ∧ Outside base 512 128 t.mem t'.mem ∧
    env t'.mem base = power250Env (env t.mem base) ∧ t'.v .v31 = t.v .v31
  pub _ _ := True

/-- **A call of `vg_gf25519_r64_pow250`**, with the return address kept in `v31`, as `power250`. -/
theorem powCall_spec (base : Addr) : ISpec (large := large) base powCall power250Env := by
  intro s hs
  unfold powCall
  rw [WP.seq_iff]
  refine WP.mono (insOf_ok [(.x30, .v31, 0)] s (by decide) (by decide))
    fun s₁ ⟨g₁, m₁, r₁, w₁, sp₁, l₁, _⟩ => ?_
  rw [WP.seq_iff]
  have hcov : Covers [⟨base, 4096⟩] s₁.wr := Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨⟨base, workSize large⟩, by rw [w₁]; exact hs.wr, 0, (BitVec.add_zero _).symm,
      workSize_ge large⟩
  have hx0 : s₁.gpr .x0 = base := by rw [g₁]; exact hs.x0
  refine WP.callV (k := powK base) (rd := []) (wr := [⟨base, 4096⟩]) ?hv
    ⟨rfl, rfl, by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hx0],
      by have := workSize_ge large; have := hs.nowrap; omega_arith⟩
    (Covers.right hcov) hcov ?_ (by decide +kernel)
  case hv =>
    intro t ⟨_, hwr, h0, hn⟩
    obtain ⟨tr, t', he, hg, hrd, hwr', hsp, hmem, hev⟩ :=
      powFn_ok (s := t) (base := base) ⟨h0, by rw [hwr]; exact List.mem_singleton_self _, hn⟩
    exact ⟨tr, t', he, ⟨fun r hr => hg r (powFn_preserved r hr), hsp, Exec.preservedV he powFn_keepsV⟩,
      fun r hr => hg r (.inl hr), hmem, hev, Exec.vec powFn_v31 he⟩
  intro t hrd hwr hsp _ _ _ _ ⟨hg, hmem, hev, hv31⟩
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, m₁] at hg hmem hev
  refine WP.mono (umovOf_ok [(.x30, .v31, 0)] t (by decide) (by decide))
    fun u ⟨um, ur, uw, usp, uls, uoth⟩ => ?_
  have l30 : u.gpr .x30 = s.gpr .x30 := by
    rw [uls _ List.mem_cons_self, ← l₁ _ List.mem_cons_self]
    exact congrArg (BitVec.extractLsb' (64 * 0) 64) hv31
  refine ⟨⟨fun r hr h19 => ?_, by rw [ur, hrd, r₁], by rw [uw, hwr, w₁], by rw [usp, hsp, sp₁],
    by rw [um]; exact hmem⟩, by rw [um, hev]⟩
  by_cases h30 : r = .x30
  · rw [h30]; exact l30
  · have hl : r ∉ linkRegs := by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hr (by rw [h]; decide), fun h => hr (by rw [h]; decide), h30⟩
    rw [uoth r (by simpa using h30), hg r hr, State.callEntry_gpr _ hl, g₁]

def rootEnv (e : Env) : Env := opSqrMul 15 15 2 2 (power250Env e)

theorem sqrMul_v31 : ∀ i ∈ instrs (sqrMul T1 T1 2 Z2), vclobbers i .v31 = false := fun i hi => by
  have h := List.all_eq_true.mp (by rw [← Code.allInstrs_eq]; exact (by decide +kernel :
    (sqrMul T1 T1 2 Z2).allInstrs (fun i => !vclobbers i .v31) = true)) i hi
  simpa using h

theorem rootPower_spec (base : Addr) : ISpec (large := large) base Impl.Ed25519.AArch64.rootPower rootEnv :=
  (powCall_spec base).seq
    (linked_spec base (sqrMul_spec base 15 15 2 ⟨by decide, by decide⟩ 2 (by decide) (by decide)) sqrMul_v31)

open VG.Proof.X25519 (sqn pw pw_one pw_mul sqn_pw pow_pw)

/-- The chain, with each squaring's product in the order it is computed in. -/
def rootChain (z : Spec.X25519.Fe) : Spec.X25519.Fe :=
  let t0 := sqn z 1
  let t1 := z * sqn t0 2
  let t0 := t0 * t1
  let t1 := t1 * sqn t0 1
  let t1 := t1 * sqn t1 5
  let t2 := t1 * sqn t1 10
  let t2 := t2 * sqn t2 20
  let t1 := t1 * sqn t2 10
  let t2 := t1 * sqn t1 50
  let t2 := t2 * sqn t2 100
  let t1 := t1 * sqn t2 50
  z * sqn t1 2

theorem rootChain_eq (z : Spec.X25519.Fe) : rootChain z = VG.Proof.Ed25519.rootPower z := by
  rw [VG.Proof.Ed25519.rootPower_eq, pow_pw, ← congrArg rootChain (pw_one z)]
  simp only [rootChain, pw_mul, sqn_pw]
  exact congrArg (pw z) (by decide)

theorem rootEnv_eval (e : Env) : rootEnv e 15 = VG.Proof.Ed25519.rootPower (e 2) := by
  rw [← rootChain_eq]
  simp only [↓reduceIte, rootEnv, power250Env, opMul, opSqn, opSqrMul, Fun.update_apply]
  rfl

theorem rootPower_ok {s : State} {base : Addr} (hs : Scr s base large) :
    WP isa Impl.Ed25519.AArch64.rootPower s fun t => IKeep base s t ∧
      env t.mem base 15 = VG.Proof.Ed25519.rootPower (env s.mem base 2) :=
  WP.mono (rootPower_spec base s hs) fun _ ⟨hk, hv⟩ => ⟨hk, by rw [hv, rootEnv_eval]⟩

end VG.Proof.Ed25519.AArch64
