module

public import VerifiedGarbage.Impl.Sm4.PPC64LE.Prepared
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Sm4.Contract
public import VerifiedGarbage.Proof.Sm4.PPC64LE.Blocks
public import VerifiedGarbage.Proof.Sm4.PPC64LE.Ecb
public import VerifiedGarbage.Proof.Sm4.Prepared
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Sm4.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Sm4.PPC64LE.Lit

/-!
# SM4's prepared round keys and batches on PPC64LE

`prep_correct` and `crypt_correct`: `vg_sm4_prepare_keys` and
`vg_sm4_crypt_prepared` against `Proof.Sm4.Prepared`, with `layout`: the
table is the round keys in the order the rounds use them (`KeysAt`). A
batch's loop is eight times four rounds on the four groups
(`rounds4_run`), whose state after `m` of them is `quads` of the blocks'
words.
-/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd VG.Impl.Sm4.PPC64LE
open VG.Proof.Sm4 (specDirPPC64LE)
open VG.Proof.Sm4.Prepared (Holds Keeps)

/-- The table's slots, as a byte range. -/
def layout : Prepared.Layout where
  table := [(8 * tableSlot, 128)]
  encode k d i := (keyEntry k (ofSpecDir d) ((i - 8 * tableSlot) / 4)).extractLsb' (8 * (i % 4)) 8
  buf := 8 * tailSlot
  blocks := 16
  prepScratch := [(8 * tableSlot, 128)]
  cryptScratch := [(8 * tailSlot, 256)]
  size := 8 * slots

theorem size_eq : layout.size = 8 * slots := rfl

/-! ## The table -/

/-- The round keys `k` in the order of `d`, in the working space at `B`. -/
def KeysAt (m : Mem) (B : Addr) (k : Spec.Sm4.Schedule) (d : Dir) : Prop :=
  ∀ e < 32, m.readW (B + BitVec.ofNat 64 (256 + 4 * e)) 32 = keyEntry k d e

theorem byte_of_readW (m : Mem) (a : Addr) {j : Nat} (hj : j < 4) :
    m (a + BitVec.ofNat 64 j) = (m.readW a 32).extractLsb' (8 * j) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 4) hj]
  simp only [Mem.readW]
  rfl

theorem holds_of_keys {m : Mem} {B : Addr} {k : Spec.Sm4.Schedule} {d : Spec.Sm4.Direction}
    (h : KeysAt m B k (ofSpecDir d)) : Holds layout m B k d := by
  intro r hr i hi
  rw [List.mem_singleton.mp hr] at hi ⊢
  replace hi : i < 128 := hi
  show m (B + BitVec.ofNat 64 (256 + i)) = (keyEntry k (ofSpecDir d) ((256 + i - 256) / 4)).extractLsb' (8 * ((256 + i) % 4)) 8
  rw [show 256 + i - 256 = i by omega, show (256 + i) % 4 = i % 4 by omega, ← h (i / 4) (by omega),
    ← byte_of_readW m _ (by omega), VG.Offset.add_add, show 256 + 4 * (i / 4) + i % 4 = 256 + i by omega]

theorem keys_of_holds {m : Mem} {B : Addr} {k : Spec.Sm4.Schedule} {d : Spec.Sm4.Direction}
    (h : Holds layout m B k d) : KeysAt m B k (ofSpecDir d) := by
  refine fun e he => ext_bytes32 fun j hj => ?_
  have := h _ (List.mem_singleton_self _) (4 * e + j) (by show 4 * e + j < 128; omega)
  replace this : m (B + BitVec.ofNat 64 (256 + (4 * e + j))) =
    (keyEntry k (ofSpecDir d) ((256 + (4 * e + j) - 256) / 4)).extractLsb' (8 * ((256 + (4 * e + j)) % 4)) 8 := this
  rw [show (256 + (4 * e + j) - 256) / 4 = e by omega, show (256 + (4 * e + j)) % 4 = j by omega] at this
  rw [← this, ← byte_of_readW m _ hj, VG.Offset.add_add, Nat.add_assoc]

/-- The half `h` of a doubleword in memory. -/
theorem readW_half (m : Mem) (a : Addr) {h : Nat} (hh : h < 2) :
    m.readW (a + BitVec.ofNat 64 (4 * h)) 32 = (m.readW a 64).extractLsb' (32 * h) 32 := by
  have := read_extract m a (n := 8) (k := 4 * h) (l := 4) (by omega)
  simp only [Mem.readW, BitVec.setWidth_eq]
  exact this.symm.trans (by rw [show 8 * (4 * h) = 32 * h by omega])

theorem half_rotr (x : BitVec 64) {h : Nat} (hh : h < 2) :
    (x.rotateRight 32).extractLsb' (32 * h) 32 = x.extractLsb' (32 * (1 - h)) 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_rotateRight]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · simp only [show 32 * 0 + i < 64 - 32 % 64 by omega, ite_true]; exact congrArg _ (by omega)
  · simp only [show ¬ 32 * 1 + i < 64 - 32 % 64 by omega, ite_false, show 32 * 1 + i < 64 by omega, decide_true, Bool.true_and]
    exact congrArg _ (by omega)

/-- What a pair of round keys is stored as. -/
def pairOf : Dir → BitVec 64 → BitVec 64
  | .encrypt, x => x
  | .decrypt, x => x.rotateRight 32

/-- The doubleword of the schedule that it comes from. -/
def pairAt : Dir → Nat → Nat
  | .encrypt, n => n
  | .decrypt, n => 15 - n

theorem pair_entry (d : Dir) (m : Mem) (p : Addr) {n h : Nat} (hn : n < 16) (hh : h < 2) :
    (pairOf d (m.readW (p + BitVec.ofNat 64 (8 * pairAt d n)) 64)).extractLsb' (32 * h) 32 =
      keyEntry (Spec.Sm4.scheduleAt m p) d (2 * n + h) := by
  cases d
  · rw [pairOf, ← readW_half _ _ hh, VG.Offset.add_add, pairAt, show 8 * n + 4 * h = 4 * (2 * n + h) by omega,
      schedule_readW _ _ _ (by omega)]
    rfl
  · rw [pairOf, half_rotr _ hh, ← readW_half _ _ (by omega), VG.Offset.add_add, pairAt,
      show 8 * (15 - n) + 4 * (1 - h) = 4 * (31 - (2 * n + h)) by omega, schedule_readW _ _ _ (by omega)]
    rfl

theorem keyPair_run (d : Dir) {n : Nat} (hn : n < 16) (s : State)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 (8 * pairAt d n)) 8)
    (hw : InRegions s.wr (s.gpr .r5 + BitVec.ofNat 64 (256 + 8 * n)) 8) :
    ∃ t, runBlock isa (keyPair d n) s = some t ∧ Same [.r9] [] s t ∧
      t.mem = s.mem.writeW (s.gpr .r5 + BitVec.ofNat 64 (256 + 8 * n))
        (pairOf d (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 (8 * pairAt d n)) 64)) := by
  have e8 : 8 * (tableSlot + n) = 256 + 8 * n := by rw [tableSlot_eq]; omega
  let a := s.write .r9 (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 (8 * pairAt d n)) 64)
  have sa : Same [.r9] [] s a := .write _ _ _
  have fin : ∀ b : State, Same [.r9] [] s b → Same [.r9] [] s
      { b with mem := b.mem.writeW (b.gpr .r5 + BitVec.ofNat 64 (8 * (tableSlot + n))) (b.gpr .r9) } := fun b h =>
    ⟨h.gpr, fun x hx => (by cases x <;> rfl : _ = b.readX x).trans (h.vec x hx), h.rd, h.wr, h.sp, h.lr, h.syms⟩
  cases d
  · refine ⟨_, by rw [keyPair, runBlock_cons, exec_load_d (off := 8 * n) (by decide) (by omega) hr, runStep_some,
      runBlock_cons, exec_store_d (by decide) (by omega) (by rw [e8]; exact hw), runStep_some, runBlock_nil]; rfl, fin a sa, ?_⟩
    rw [e8]
    exact congrArg (s.mem.writeW _) (gpr_write_self s .r9 _)
  · let b := a.write .r9 ((a.gpr .r9).rotateRight 32)
    have sb : Same [.r9] [] s b := sa.trans (.write _ _ _)
    refine ⟨_, by rw [keyPair, runBlock_cons, exec_load_d (off := 8 * (15 - n)) (by decide) (by omega) hr, runStep_some,
      runBlock_cons, exec_rotr_d (by decide), runStep_some, runBlock_cons,
      exec_store_d (by decide) (by omega) (by rw [e8]; exact hw), runStep_some, runBlock_nil]; rfl, fin b sb, ?_⟩
    rw [e8]
    refine congrArg (s.mem.writeW _) ((gpr_write_self a .r9 _).trans ?_)
    rw [gpr_write_self]; rfl

theorem keyPairs_run (d : Dir) (s : State) {ws : Region} (hk : (⟨s.gpr .r3, 128⟩ : Region) ∈ s.rd) (hw : ws ∈ s.wr)
    (hb : ws.base = s.gpr .r5) (hl : 8 * slots ≤ ws.len) (hd : Region.Disjoint ⟨s.gpr .r3, 128⟩ ws) : ∀ n ≤ 16,
    ∃ t, runBlock isa ((List.range n).flatMap (keyPair d)) s = some t ∧ Same [.r9] [] s t ∧
      Frame [⟨s.gpr .r5 + BitVec.ofNat 64 256, 128⟩] s.mem t.mem ∧
      ∀ m < n, t.mem.readW (s.gpr .r5 + BitVec.ofNat 64 (256 + 8 * m)) 64 =
        pairOf d (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 (8 * pairAt d m)) 64) := by
  have hp : ∀ n < 16, pairAt d n < 16 := fun n hn => by cases d <;> simp only [pairAt] <;> omega
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega)
    have r3 : a.gpr .r3 = s.gpr .r3 := sa.gpr _ (by decide)
    have r5 : a.gpr .r5 = s.gpr .r5 := sa.gpr _ (by decide)
    have hpn := hp n (by omega)
    obtain ⟨b, eb, sb, mb⟩ := keyPair_run d (n := n) (by omega) a
      (by rw [r3, sa.rd]; exact ⟨_, List.mem_append_left _ hk, VG.Offset.contains_base _ (by omega) (by omega)⟩)
      (by rw [r5, sa.wr]; refine ⟨_, hw, ?_⟩; rw [← hb]; rw [slots_eq] at hl
          exact VG.Offset.contains_base ws.base (by omega) (by omega))
    rw [r3, r5] at mb
    refine ⟨b, ?_, sa.trans sb, ?_, fun m hm => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea eb
    · rw [mb]
      refine fa.writeW List.mem_cons_self _ ?_
      exact VG.Offset.contains _ (by omega) (by omega) (by omega)
    · rw [mb]
      by_cases e : m = n
      · subst e
        rw [Mem.readW_writeW_self64]
        refine congrArg (pairOf d) (fa.readW (r := ⟨s.gpr .r3, 128⟩) (VG.Offset.contains_base _ (by omega) (by omega)) (fun r hr => ?_) (by decide))
        rw [List.mem_singleton.mp hr, ← hb]
        exact hd.sub_right (VG.Offset.sub_base ws.base (by rw [slots_eq] at hl; omega))
      · rw [← va m (by omega)]
        exact (Frame.refl [⟨s.gpr .r5 + BitVec.ofNat 64 (256 + 8 * n), 8⟩] a.mem |>.writeW List.mem_cons_self _
          (Region.contains_self _ _)).readW (Region.contains_self _ _) (fun r hr => by
            rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide)

/-! ## The preparation -/

/-- `vg_sm4_prepare_keys` on PPC64LE. -/
def prepPPC64LE : Contract PPC64LE.isa where
  pre s :=
    let sched : Region := ⟨s.gpr .r3, 128⟩
    let ws : Region := ⟨s.gpr .r5, (s.gpr .r6).toNat * 8⟩
    s.rd = [sched] ∧ s.wr = [ws] ∧ sched.Disjoint ws ∧ (s.gpr .r3).toNat + 128 ≤ 2 ^ 64 ∧
      (s.gpr .r5).toNat + (s.gpr .r6).toNat * 8 ≤ 2 ^ 64 ∧ (s.gpr .r4).toNat ≤ 1 ∧
      layout.size ≤ 8 * (s.gpr .r6).toNat
  post s s' :=
    Holds layout s'.mem (s.gpr .r5) (Spec.Sm4.scheduleAt s.mem (s.gpr .r3))
        (Proof.Sm4.directionOf (s.gpr .r4).toNat) ∧
      Keeps (s.gpr .r5) (s.gpr .r6).toNat layout.prepScratch s.mem s'.mem
  pub s₁ s₂ :=
    s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.sp = s₂.sp

theorem abi_of_same {gs : List Reg} {ch : List VSR} {s t : State} (h : Same gs ch s t) (hg : ∀ r ∈ preserved, r ∉ gs) :
    abiPreserved s t := ⟨fun r hr => h.gpr r (hg r hr), h.sp, h.lr⟩

/-- A frame inside the working space, as the layout says it. -/
theorem keeps_of_frame {m m' : Mem} {ws : Addr} {wsLen o n : Nat} (hf : Frame [⟨ws + BitVec.ofNat 64 o, n⟩] m m')
    (fit : 8 * wsLen ≤ 2 ^ 64) (ho : o + n ≤ 2 ^ 64) : Keeps ws wsLen [(o, n)] m m' := fun i hi hout =>
  hf _ fun r hr hc => by
    rw [List.mem_singleton.mp hr] at hc
    have := (VG.Offset.lt_iff (ws + BitVec.ofNat 64 i) ws ho).1 (by simp only [Region.Contains] at hc; omega)
    rw [Mem.sub_ofNat_toNat ws (by omega)] at this
    have := hout _ (List.mem_singleton_self _)
    simp only at this
    omega

theorem ofSpecDir_specDirA (d : Dir) : ofSpecDir (specDirPPC64LE d) = d := by cases d <;> rfl

theorem prep_correct (s : State) (hs : prepPPC64LE.pre s) :
    ∃ t s', Exec isa prepareKeys s t s' ∧ abiPreserved s s' ∧ prepPPC64LE.post s s' := by
  obtain ⟨hrd, hwr, dSS, fitK, fitW, -, hsz⟩ := hs
  rw [size_eq] at hsz
  have key : ∀ d, WP isa (.block ((List.range 16).flatMap (keyPair d))) s fun s' => abiPreserved s s' ∧
      KeysAt s'.mem (s.gpr .r5) (Spec.Sm4.scheduleAt s.mem (s.gpr .r3)) d ∧
      Keeps (s.gpr .r5) (s.gpr .r6).toNat layout.prepScratch s.mem s'.mem := fun d => by
    obtain ⟨t, e, st, f, v⟩ := keyPairs_run d s (ws := ⟨s.gpr .r5, (s.gpr .r6).toNat * 8⟩) (by rw [hrd]; exact List.mem_cons_self)
      (by rw [hwr]; exact List.mem_cons_self) rfl (by show 8 * slots ≤ (s.gpr .r6).toNat * 8; omega) dSS 16 (by decide)
    refine WP.of_runBlock ⟨t, e, abi_of_same st (by decide), fun e he => ?_, keeps_of_frame f (by omega) (by decide)⟩
    have := readW_half t.mem (s.gpr .r5 + BitVec.ofNat 64 (256 + 8 * (e / 2))) (h := e % 2) (by omega)
    rw [VG.Offset.add_add, show 256 + 8 * (e / 2) + 4 * (e % 2) = 256 + 4 * e by omega, v _ (by omega),
      pair_entry d _ _ (by omega) (by omega), show 2 * (e / 2) + e % 2 = e by omega] at this
    exact this
  have w : WP isa prepareKeys s fun s' => abiPreserved s s' ∧
      KeysAt s'.mem (s.gpr .r5) (Spec.Sm4.scheduleAt s.mem (s.gpr .r3)) (dirOf (s.gpr .r4)) ∧
      Keeps (s.gpr .r5) (s.gpr .r6).toNat layout.prepScratch s.mem s'.mem := by
    by_cases h0 : s.gpr .r4 = 0
    · rw [show dirOf (s.gpr .r4) = .encrypt by simp only [dirOf, h0, ite_true]]
      exact WP.ite true (by rw [eval_zero, h0]; rfl) (fun _ => key .encrypt) fun h => by cases h
    · rw [show dirOf (s.gpr .r4) = .decrypt by simp only [dirOf, h0, ite_false]]
      exact WP.ite false (by rw [eval_zero]; simpa using h0) (fun h => by cases h) fun _ => key .decrypt
  obtain ⟨t, s', he, ha, hk, hf⟩ := w
  refine ⟨t, s', he, ha, holds_of_keys ?_, hf⟩
  rw [← specDirA_dirOf, ofSpecDir_specDirA]
  exact hk

/-! ## A batch -/

/-- `vg_sm4_crypt_prepared` on PPC64LE. -/
def cryptPPC64LE : Contract PPC64LE.isa where
  pre s :=
    let ws : Region := ⟨s.gpr .r3, (s.gpr .r4).toNat * 8⟩
    s.rd = [] ∧ s.wr = [ws] ∧ (s.gpr .r3).toNat + (s.gpr .r4).toNat * 8 ≤ 2 ^ 64 ∧
      layout.size ≤ 8 * (s.gpr .r4).toNat ∧ ∃ k d, Holds layout s.mem (s.gpr .r3) k d
  post s s' :=
    (∀ k d, Holds layout s.mem (s.gpr .r3) k d →
      Spec.Sm4.blocksAt s'.mem (s.gpr .r3 + BitVec.ofNat 64 layout.buf) layout.blocks =
        Spec.Sm4.ecb k d (Spec.Sm4.blocksAt s.mem (s.gpr .r3 + BitVec.ofNat 64 layout.buf) layout.blocks)) ∧
      Keeps (s.gpr .r3) (s.gpr .r4).toNat layout.cryptScratch s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.sp = s₂.sp

theorem specDirA_ofSpecDir (d : Spec.Sm4.Direction) : specDirPPC64LE (ofSpecDir d) = d := by cases d <;> rfl

theorem blocks_of (B : Addr) {m m' : Mem} {k : Spec.Sm4.Schedule} {d : Spec.Sm4.Direction}
    (h : ∀ j < 16, Spec.Sm4.blockAt m' (B + BitVec.ofNat 64 (8 * tailSlot + 16 * j)) =
        Proof.Sm4.blockFn k d (Spec.Sm4.blockAt m (B + BitVec.ofNat 64 (8 * tailSlot + 16 * j)))) :
    Spec.Sm4.blocksAt m' (B + BitVec.ofNat 64 layout.buf) layout.blocks =
      Spec.Sm4.ecb k d (Spec.Sm4.blocksAt m (B + BitVec.ofNat 64 layout.buf) layout.blocks) := by
  rw [Proof.Sm4.ecb_eq]
  simp only [Spec.Sm4.blocksAt, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  simp only [List.mem_range] at hj
  simp only [Function.comp_apply, VG.Offset.add_add]
  exact h j hj

/-- The words of the sixteen blocks. -/
def blk (m : Mem) (b : Addr) (j k : Nat) : Spec.Sm4.Block := Spec.Sm4.blockAt m (b + BitVec.ofNat 64 (blockOff j k))

theorem blockOff_eq (j k : Nat) : blockOff j k = 0 + 16 * (4 * j + k) := by rw [blockOff, tailSlot_eq]

/-- The registers a batch writes. -/
def allX : List VSR := consts ++ bch ++ xs 4

theorem gregs_mem : ∀ j < 4, ∀ x ∈ gregs j, x ∈ xs 4 := by decide
theorem gregs_sep : ∀ i < 4, ∀ j < 4, i = j ∨ ∀ w < 4, xr (4 * i + w) ∉ gregs j ++ bch := by decide

theorem loadGroups_run (s : State) (h : Ctls s.readX) (hl : Regs .enc s.readX) {len : Nat}
    (hw : (⟨s.gpr .r3, len⟩ : Region) ∈ s.wr) (hlen : 8 * slots ≤ len) :
    ∀ n ≤ 4, ∃ t, runBlock isa ((List.range n).flatMap fun j => loadGroup .r3 (blockOff j) j) s = some t ∧
      Same [.r11] allX s t ∧ t.mem = s.mem ∧ Ctls t.readX ∧ Regs .enc t.readX ∧
      ∀ j < n, ∀ e < 4, ∀ w < 4, lane t.readX j e w = Proof.Sm4.ofBlock (blk s.mem (s.gpr .r3) j e) w := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, rfl, h, hl, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, ma, ca, ra, va⟩ := ih (by omega)
    have r3 : a.gpr .r3 = s.gpr .r3 := sa.gpr _ (by decide)
    obtain ⟨b, eb, sb, mb, vb⟩ := loadGroup_run (base := .r3) (by decide) (blockOff n) (j := n) (by omega) a ca
      (fun k hk => by rw [blockOff_eq]; omega) (fun k hk => by
        rw [slots_eq] at hlen
        rw [r3, sa.rd, sa.wr, blockOff_eq]
        exact ⟨_, List.mem_append_right _ hw, VG.Offset.contains_base _ (by omega) (by omega)⟩)
    have cb : ∀ x ∈ consts, b.readX x = a.readX x := fun x hx => sb.vec x fun hm =>
      (List.mem_append.mp hm).elim (fun h => (xs_ne (by decide) (gregs_mem n (by omega) x h)).2.1 hx)
        ((show ∀ x ∈ consts, x ∉ bch by decide) x hx)
    refine ⟨b, ?_, sa.trans (sb.imp (fun _ h => h) fun x hx => ?_), mb.trans ma, ca.congr fun x hx => cb x (ctlRegs_consts x hx), ra.congr cb,
      fun j hj e he w hw => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea eb
    · rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_right _ (gregs_mem n (by omega) x h)
      · exact List.mem_append_left _ (List.mem_append_right _ h)
    · by_cases ej : j = n
      · subst ej; rw [vb e he w hw, ma, r3]; rfl
      · rw [lane, sb.vec _ ((gregs_sep j (by omega) n (by omega)).resolve_left ej w hw)]
        exact va j (by omega) e he w hw

/-! ### The rounds -/

/-- After `8 - n` times four rounds, from the state `s` with the round keys `K`. -/
structure RInv (s : State) (K : Nat → BitVec 32) (n : Nat) (t : State) : Prop where
  pos : 1 ≤ n ∧ n ≤ 8
  same : Same [.r10, .r11] allX s t
  mem : t.mem = s.mem
  ctls : Ctls t.readX
  regs : Regs .enc t.readX
  r10 : t.gpr .r10 = BitVec.ofNat 64 (256 + 16 * (8 - n))
  r11 : t.gpr .r11 = BitVec.ofNat 64 n
  lanes : ∀ j < 4, ∀ e < 4, ∀ w < 4, lane t.readX j e w = Proof.Sm4.quads .enc K (8 - n) (lane s.readX j e) w

theorem rch_allX : ∀ x ∈ rch 4, x ∈ allX := by decide

theorem rounds_wp {s : State} {len : Nat} (hw : (⟨s.gpr .r3, len⟩ : Region) ∈ s.wr) (hlen : 8 * slots ≤ len)
    (hc : Ctls s.readX) (hl : Regs .enc s.readX) {k : Spec.Sm4.Schedule} {d : Dir} (hk : KeysAt s.mem (s.gpr .r3) k d)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 256) (h11 : s.gpr .r11 = BitVec.ofNat 64 8) :
    WP isa (.loop (.block cryptBody) (.nonzero .d .r11)) s fun t => Same [.r10, .r11] allX s t ∧ t.mem = s.mem ∧
      Ctls t.readX ∧ ∀ j < 4, ∀ e < 4, ∀ w < 4,
        lane t.readX j e w = Proof.Sm4.quads .enc (keyEntry k d) 8 (lane s.readX j e) w := by
  refine WP.loop (M := isa) (RInv s (keyEntry k d)) (fun n t h => ?_) 8 s
    ⟨by decide, .refl _ _ s, rfl, hc, hl, h10, h11, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨hn, st, mt, ct, rt, t10, t11, lt⟩ := h
  have hslots := slots_eq
  have t3 : t.gpr .r3 = s.gpr .r3 := st.gpr _ (by decide)
  have ea := exec_lxvd2x .v16 .r3 .r10 t (by decide) (by
    rw [t3, t10, st.rd, st.wr]
    exact ⟨_, List.mem_append_right _ hw, VG.Offset.contains_base _ (by omega) (by omega)⟩)
  rw [t3, t10, mt, writeV_eq] at ea
  let v := swapDwords (s.mem.read (s.gpr .r3 + BitVec.ofNat 64 (256 + 16 * (8 - n))) 16)
  let a := t.writeX (.v .v16) v
  have ca : ∀ x ∈ consts, a.readX x = t.readX x := fun x hx =>
    readX_writeX_of_ne _ _ fun h => by subst h; exact absurd hx (by decide)
  obtain ⟨b, eb, sb, mb, lb⟩ := (rounds4_run (l := .enc) (n := 4) (by decide) (s := a) (rt.congr ca) (e := (· ^^^ 1))
    (fun i hi => xor1_lt hi) (K := keyEntry k d) (m := 8 - n) fun i hi => by
      rw [readX_writeX_self, vword_load _ _ (xor1_lt hi), xor1_xor1, VG.Offset.add_add,
        show 256 + 16 * (8 - n) + 4 * i = 256 + 4 * (4 * (8 - n) + i) by omega, hk _ (by omega)]).same
  have cb : ∀ x ∈ consts, b.readX x = t.readX x := fun x hx =>
    (sb.vec x (rch_consts (by decide) (.inl hx))).trans (ca x hx)
  let c := b.write .r10 (b.gpr .r10 + BitVec.ofNat 64 16)
  let u := c.write .r11 (c.gpr .r11 - BitVec.ofNat 64 1)
  have ma : a.mem = t.mem := (OnlyX.writeX t _ _).mem
  have b10 : b.gpr .r10 = t.gpr .r10 := (sb.gpr _ (by decide)).trans (congrFun (OnlyX.writeX t _ _).gpr _)
  have b11 : b.gpr .r11 = t.gpr .r11 := (sb.gpr _ (by decide)).trans (congrFun (OnlyX.writeX t _ _).gpr _)
  have u10 : u.gpr .r10 = BitVec.ofNat 64 (256 + 16 * (8 - (n - 1))) := by
    rw [gpr_write_of_ne _ _ (by decide), gpr_write_self, b10, t10, ← BitVec.ofNat_add,
      show 256 + 16 * (8 - n) + 16 = 256 + 16 * (8 - (n - 1)) by omega]
  have u11 : u.gpr .r11 = BitVec.ofNat 64 (n - 1) := by
    rw [gpr_write_self, gpr_write_of_ne _ _ (by decide), b11, t11, VG.Offset.ofNat_sub_ofNat (by omega)]
  have su : Same [.r10, .r11] allX s u := st.trans (((Same.writeX t _ _).imp nil_sub (by decide)).trans
    ((sb.imp nil_sub rch_allX).trans (((Same.write b _ _).imp (by decide) nil_sub).trans
      ((Same.write c _ _).imp (by decide) nil_sub))))
  have xu : ∀ x, u.readX x = b.readX x := fun x => (readX_write c _ _ x).trans (readX_write b _ _ x)
  have mu : u.mem = s.mem := mb.trans (ma.trans mt)
  have lu : ∀ j < 4, ∀ e < 4, ∀ w < 4,
      lane u.readX j e w = Proof.Sm4.quads .enc (keyEntry k d) (8 - (n - 1)) (lane s.readX j e) w := by
    intro j hj e he w hw
    rw [lane, xu, show 8 - (n - 1) = 8 - n + 1 by omega]
    refine (lb j hj e he w hw).trans (quad_congr _ _ _ (fun w hw => ?_) w hw)
    rw [lane, readX_writeX_of_ne _ _ (xr_tmps _ (by omega)).2.2.1]
    exact lt j hj e he w hw
  have cu : Ctls u.readX := ct.congr fun x hx => (xu x).trans (cb x (ctlRegs_consts x hx))
  refine WP.of_runBlock ⟨u, ?_, ?_⟩
  · refine run_append (run_append (t := a) ?_ eb) ?_
    · rw [runBlock_cons, ea, runStep_some, runBlock_nil]
    · rw [runBlock_cons, exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_subi (by decide) (by decide),
        runStep_some, runBlock_nil]
  · have ev : isa.eval (.nonzero .d .r11) u = some !(BitVec.ofNat 64 (n - 1) == 0) := by rw [eval_nonzero_beq, u11]
    rcases (by omega : n = 1 ∨ 1 < n) with rfl | h1
    · exact .inl ⟨ev, su, mu, cu, lu⟩
    · refine .inr ⟨ev.trans ?_, n - 1, by omega, by omega, su, mu, cu, rt.congr fun x hx => (xu x).trans (cb x hx), u10, u11, lu⟩
      have : BitVec.ofNat 64 (n - 1) ≠ 0 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this; omega
      rw [beq_eq_false_iff_ne.mpr this]; rfl

/-! ### The blocks back -/

theorem storeGroup_run {s : State} (h : Ctls s.readX) {len : Nat} (hw : (⟨s.gpr .r3, len⟩ : Region) ∈ s.wr)
    (hlen : 8 * slots ≤ len) {j : Nat} (hj : j < 4) {z : Nat → Nat → BitVec 32} (hz : Turned s.readX fun e i => z e (3 - i)) : ∀ n ≤ 4,
    ∃ t, runBlock isa ((List.range n).flatMap fun k => storeBlock .r3 (blockOff j k) k) s = some t ∧
      Same [.r11] [.v .v16] s t ∧ Frame [⟨s.gpr .r3 + BitVec.ofNat 64 (0 + 64 * j), 16 * n⟩] s.mem t.mem ∧
      ∀ k < n, blk t.mem (s.gpr .r3) j k = Proof.Sm4.outBlock (z k) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega)
    have r3 : a.gpr .r3 = s.gpr .r3 := sa.gpr _ (by decide)
    have za : Turned a.readX fun e i => z e (3 - i) := fun e he i hi => by
      rw [sa.vec _ (by split <;> decide), sa.vec _ (by split <;> decide)]; exact hz e he i hi
    have hslots := slots_eq
    obtain ⟨b, eb, sb, fb, vb⟩ := storeBlock_run (base := .r3) (by decide) (off := blockOff j n) (k := n) (by omega)
      (h.congr fun x hx => sa.vec x fun hm => by rw [List.mem_singleton.mp hm] at hx; exact absurd hx (by decide)) za
      (by rw [blockOff_eq]; omega)
      (by rw [r3, sa.wr, blockOff_eq]; exact ⟨_, hw, VG.Offset.contains_base _ (by omega) (by omega)⟩)
    rw [r3] at fb vb
    refine ⟨b, ?_, sa.trans sb, ?_, fun k hk => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea eb
    · refine (fa.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans (fb.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega)
      · rw [List.mem_singleton.mp hr, blockOff_eq]; exact VG.Offset.sub _ (by omega) (by omega)
    · by_cases e : k = n
      · subst e; exact vb
      · rw [← va k (by omega), blk, blockOff_eq]
        rw [blockOff_eq] at fb
        exact blockAt_frame fb (by omega) (by omega) (by omega)

theorem cryptTail_run {s : State} (h : Ctls s.readX) {len : Nat} (hw : (⟨s.gpr .r3, len⟩ : Region) ∈ s.wr)
    (hlen : 8 * slots ≤ len) : ∀ n ≤ 4,
    ∃ t, runBlock isa ((List.range n).flatMap fun j => turnGroup (3 - ·) j ++
        (List.range 4).flatMap fun k => storeBlock .r3 (blockOff j k) k) s = some t ∧
      Same [.r11] bch s t ∧ Frame [⟨s.gpr .r3 + BitVec.ofNat 64 0, 64 * n⟩] s.mem t.mem ∧
      ∀ j < n, ∀ k < 4, blk t.mem (s.gpr .r3) j k = Proof.Sm4.outBlock (lane s.readX j k) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega)
    have cx : ∀ x ∈ consts, x ∉ bch := by decide
    have ca := h.congr fun x hx => sa.vec x (cx x (ctlRegs_consts x hx))
    obtain ⟨b, eb, sb, mb, zb⟩ := (turnGroup_run ca (j := n) (by omega) (w := (3 - ·)) (fun _ _ => by omega)).same
    have r3 : b.gpr .r3 = s.gpr .r3 := (sb.gpr _ (by decide)).trans (sa.gpr _ (by decide))
    obtain ⟨c, ec, sc, fc, vc⟩ := storeGroup_run (ca.congr fun x hx => sb.vec x (cx x (ctlRegs_consts x hx))) (len := len)
      (by rw [r3, sb.wr, sa.wr]; exact hw) hlen (j := n) (by omega) zb 4 (by decide)
    rw [r3, mb] at fc
    rw [r3] at vc
    refine ⟨c, ?_, sa.trans ((sb.imp nil_sub fun _ h => h).trans (sc.imp (fun _ h => h) (by decide))), ?_,
      fun j hj k hk => ?_⟩
    · rw [List.range_succ (n := n), List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea (run_append eb ec)
    · refine (fa.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans (fc.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega)
      · rw [List.mem_singleton.mp hr]; exact VG.Offset.sub _ (by omega) (by omega)
    · by_cases e : j = n
      · subst e
        rw [vc k hk]
        refine outBlock_congr fun w hw => ?_
        rw [lane, sa.vec _ (xr_bch _ (by omega)).1, lane]
      · rw [← va j (by omega) k hk, blk, blockOff_eq]
        exact blockAt_frame fc (by omega) (by omega) (by omega)

/-! ### The function -/

/-- The rounds with the round keys in the order of `d` are its cipher. -/
theorem quads_spec (d : Dir) (sch : Spec.Sm4.Schedule) (blk : Spec.Sm4.Block) :
    Proof.Sm4.outBlock (Proof.Sm4.quads .enc (keyEntry sch d) 8 (Proof.Sm4.ofBlock blk)) =
      Proof.Sm4.blockFn sch (specDirPPC64LE d) blk := by
  cases d
  · simp only [Proof.Sm4.blockFn, specDirPPC64LE, Spec.Sm4.encryptBlock, Proof.Sm4.crypt_eq]; rfl
  · simp only [Proof.Sm4.blockFn, specDirPPC64LE, Spec.Sm4.decryptBlock, Proof.Sm4.crypt_eq]; rfl

/-- The registers a batch writes, but for the vectors. -/
def cryptGs : List Reg := [.r0, .r10, .r11]

theorem cryptBody_wp {s : State} {len : Nat} (hw : (⟨s.gpr .r3, len⟩ : Region) ∈ s.wr) (hlen : 8 * slots ≤ len)
    {k : Spec.Sm4.Schedule} {d : Dir} (hk : KeysAt s.mem (s.gpr .r3) k d) :
    WP isa cryptPrepared s fun t => Same cryptGs allX s t ∧
      Frame [⟨s.gpr .r3 + BitVec.ofNat 64 0, 256⟩] s.mem t.mem ∧
      ∀ j < 4, ∀ e < 4, blk t.mem (s.gpr .r3) j e = Proof.Sm4.blockFn k (specDirPPC64LE d) (blk s.mem (s.gpr .r3) j e) := by
  obtain ⟨a, ea, sa, ma, a10⟩ := tableAddr_run s
  obtain ⟨b, eb, sb, mb, rb, cb⟩ := setup_run .enc a a10
  have b3 : b.gpr .r3 = s.gpr .r3 := (sb.gpr _ (by decide)).trans (sa.gpr _ (by decide))
  have bw : b.wr = s.wr := sb.wr.trans sa.wr
  obtain ⟨c, ec, sc, mc, cc, rc, lc⟩ := loadGroups_run b cb rb (len := len) (by rw [b3, bw]; exact hw) hlen 4 (by decide)
  let e₁ := c.write .r10 (BitVec.ofNat 64 256)
  let e₂ := e₁.write .r11 (BitVec.ofNat 64 8)
  have xe : ∀ x, e₂.readX x = c.readX x := fun x => (readX_write e₁ _ _ x).trans (readX_write c _ _ x)
  have se : Same cryptGs allX s e₂ := (sa.imp (by decide) nil_sub).trans ((sb.imp (by decide) (by decide)).trans
    ((sc.imp (by decide) fun _ h => h).trans (((Same.write c _ _).imp (by decide) nil_sub).trans
      ((Same.write e₁ _ _).imp (by decide) nil_sub))))
  have e3 : e₂.gpr .r3 = s.gpr .r3 := se.gpr _ (by decide)
  have me : e₂.mem = s.mem := mc.trans (mb.trans ma)
  refine WP.seq (WP.of_runBlock ⟨a, ea, WP.seq (WP.of_runBlock ⟨e₂, ?_, ?_⟩)⟩)
  · refine run_append (run_append eb ec) ?_
    rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil]
    rfl
  refine WP.seq (WP.mono (rounds_wp (k := k) (d := d) (len := len) (by rw [e3, se.wr]; exact hw) hlen (cc.congr fun x _ => xe x)
    (rc.congr fun x _ => xe x) (by rw [me, e3]; exact hk) ((gpr_write_of_ne e₁ _ (by decide)).trans (gpr_write_self c _ _))
    (gpr_write_self e₁ _ _)) fun f ⟨sf, mf, cf, lf⟩ => ?_)
  have f3 : f.gpr .r3 = s.gpr .r3 := (sf.gpr _ (by decide)).trans e3
  obtain ⟨g, eg, sg, fg, bg⟩ := cryptTail_run cf (len := len) (by rw [f3, sf.wr, se.wr]; exact hw) hlen 4 (by decide)
  rw [f3] at fg bg
  rw [mf, me] at fg
  refine WP.of_runBlock ⟨g, eg, se.trans ((sf.imp (by decide) fun _ h => h).trans (sg.imp (by decide) (by decide))), fg,
    fun j hj e he => ?_⟩
  rw [bg j hj e he, ← quads_spec]
  refine outBlock_congr fun w hw => (lf j hj e he w hw).trans (quads_congr _ _ (fun w hw => ?_) 8 w hw)
  rw [lane, xe]
  refine (lc j hj e he w hw).trans ?_
  rw [mb, ma, b3]

theorem crypt_correct (s : State) (hs : cryptPPC64LE.pre s) :
    ∃ t s', Exec isa cryptPrepared s t s' ∧ abiPreserved s s' ∧ cryptPPC64LE.post s s' := by
  obtain ⟨-, hwr, fitW, hsz, k₀, d₀, hH⟩ := hs
  rw [size_eq] at hsz
  have hw : (⟨s.gpr .r3, (s.gpr .r4).toNat * 8⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_self
  have wp : ∀ k d, Holds layout s.mem (s.gpr .r3) k d → _ := fun k d hk =>
    cryptBody_wp hw (by omega) (keys_of_holds hk)
  obtain ⟨t, s', he, hS, hF, -⟩ := wp k₀ d₀ hH
  refine ⟨t, s', he, abi_of_same hS (by decide), fun k d hk => ?_, keeps_of_frame hF (by omega) (by decide)⟩
  obtain ⟨t₂, s₂, he₂, -, -, hB⟩ := wp k d hk
  obtain ⟨-, rfl⟩ := Exec.det he he₂
  refine blocks_of _ fun j hj => ?_
  have := hB (j / 4) (by omega) (j % 4) (by omega)
  rw [specDirA_ofSpecDir, blk, blk, blockOff, show 4 * (j / 4) + j % 4 = j by omega] at this
  exact this

/-! ## For the callers -/

/-- The table's offsets: in the functions' slots, outside the tail buffer. -/
theorem table_off {r : Nat × Nat} (hr : r ∈ layout.table) {i : Nat} (hi : i < r.2) :
    r.1 + i + 1 ≤ 8 * slots ∧ (r.1 + i + 1 ≤ 8 * tailSlot ∨ 8 * tailSlot + 256 ≤ r.1 + i) := by
  rw [List.mem_singleton.mp hr] at hi ⊢
  rw [slots_eq, tailSlot_eq, tableSlot_eq]
  dsimp only at hi ⊢
  omega

/-- The table survives what a batch keeps. -/
theorem holds_of_keeps {m m' : Mem} {B : Addr} {k : Spec.Sm4.Schedule} {sd : Spec.Sm4.Direction}
    (h : Holds layout m B k sd) (hk : Keeps B slots layout.cryptScratch m m') : Holds layout m' B k sd := fun r hr i hi => by
  have := table_off hr hi
  rw [hk (r.1 + i) (by omega) fun r' hr' => by rw [List.mem_singleton.mp hr']; dsimp only; omega]
  exact h r hr i hi

/-- `vg_sm4_prepare_keys` writes neither `r5` nor `r7`. -/
theorem prep_keeps : ∀ i ∈ instrs prepareKeys, dstOf i ≠ some .r5 ∧ dstOf i ≠ some .r7 := by
  have h : (instrs prepareKeys).all (fun i => dstOf i != some .r5 && dstOf i != some .r7) = true := by
    rw [← Code.allInstrs_eq]; lit_decide
  intro i hi
  have := List.all_eq_true.mp h i hi
  simpa using this

/-- `vg_sm4_crypt_prepared` writes neither `r5` nor `r7`. -/
theorem crypt_keeps : ∀ i ∈ instrs cryptPrepared, dstOf i ≠ some .r5 ∧ dstOf i ≠ some .r7 := by
  have h : (instrs cryptPrepared).all (fun i => dstOf i != some .r5 && dstOf i != some .r7) = true := by
    rw [← Code.allInstrs_eq]; lit_decide
  intro i hi
  have := List.all_eq_true.mp h i hi
  simpa using this

theorem slots_lt : slots < 2 ^ 15 := by rw [slots_eq]; decide

theorem toNat_slots : (BitVec.ofNat 64 slots).toNat = slots := by rw [BitVec.toNat_ofNat, slots_eq]

theorem directionOf_dirBit (d : Dir) : Proof.Sm4.directionOf (BitVec.ofNat 64 (dirBit d)).toNat = specDirPPC64LE d := by
  cases d <;> rfl

/-- Block `j` of blocks transformed by ECB. -/
theorem blockAt_of_ecb {K : Spec.Sm4.Schedule} {d : Spec.Sm4.Direction} {m m' : Mem} {D : Addr} {n : Nat}
    (h : Spec.Sm4.blocksAt m' D n = Spec.Sm4.ecb K d (Spec.Sm4.blocksAt m D n)) {j : Nat} (hj : j < n) :
    Spec.Sm4.blockAt m' (D + BitVec.ofNat 64 (16 * j)) =
      Proof.Sm4.blockFn K d (Spec.Sm4.blockAt m (D + BitVec.ofNat 64 (16 * j))) := by
  have := congrArg (fun l => l[j]?) h
  rw [Proof.Sm4.ecb_eq] at this
  simpa [Spec.Sm4.blocksAt, hj] using this

end VG.Proof.Sm4.PPC64LE
