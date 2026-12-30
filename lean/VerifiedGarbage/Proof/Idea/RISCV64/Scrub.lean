module

public import VerifiedGarbage.Impl.Idea.RISCV64
public import VerifiedGarbage.Impl.Idea.RISCV64.FbFinal
public import VerifiedGarbage.Impl.Idea.RISCV64.Fn
public import VerifiedGarbage.Impl.Idea.RISCV64.Modes
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad64
public import VerifiedGarbage.Proof.Framework.RISCV64.Keep
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Idea.Inverse
public import VerifiedGarbage.Proof.Idea.RISCV64.Ecb
public import VerifiedGarbage.Proof.Idea.ScrubLocal
public import VerifiedGarbage.Proof.Modes.RISCV64.Core
public import VerifiedGarbage.Proof.Modes.RISCV64.Seq
public import VerifiedGarbage.Proof.Modes.RISCV64.SeqFinal
public import VerifiedGarbage.Proof.Modes.RISCV64.Shared
public import VerifiedGarbage.Proof.Modes.Steps
public import VerifiedGarbage.Spec.Idea.Cbc
public import VerifiedGarbage.Spec.Idea.Cfb
public import VerifiedGarbage.Spec.Idea.CfbFinal
public import VerifiedGarbage.Spec.Idea.Contract
public import VerifiedGarbage.Spec.Idea.Ofb
public import VerifiedGarbage.Spec.Idea.OfbFinal
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RISCV64.MRun
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Idea.Arith
import VerifiedGarbage.Proof.Idea.KeyBits
import VerifiedGarbage.Proof.Idea.Memory
import VerifiedGarbage.Proof.Idea.ModeBytes
import VerifiedGarbage.Proof.Idea.RISCV64.FbFinalLit
import VerifiedGarbage.Proof.Idea.RISCV64.Lit
import VerifiedGarbage.Proof.Idea.RISCV64.ModesLit
import VerifiedGarbage.Proof.Modes.RISCV64.Modes
meta import VerifiedGarbage.Impl.Idea.RISCV64
meta import VerifiedGarbage.Impl.Idea.RISCV64.FbFinal
meta import VerifiedGarbage.Impl.Idea.RISCV64.Modes
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad64
meta import VerifiedGarbage.Proof.Framework.RISCV64.Keep
meta import VerifiedGarbage.Proof.Framework.RISCV64.MRun
meta import VerifiedGarbage.Proof.Framework.RISCV64.Steps
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Idea.Arith
meta import VerifiedGarbage.Proof.Idea.Inverse
meta import VerifiedGarbage.Proof.Idea.KeyBits
meta import VerifiedGarbage.Proof.Idea.Memory
meta import VerifiedGarbage.Proof.Idea.ModeBytes
meta import VerifiedGarbage.Proof.Idea.RISCV64.Ecb
meta import VerifiedGarbage.Proof.Idea.RISCV64.FbFinalLit
meta import VerifiedGarbage.Proof.Idea.RISCV64.Lit
meta import VerifiedGarbage.Proof.Idea.RISCV64.ModesLit
meta import VerifiedGarbage.Proof.Modes.RISCV64.Core
meta import VerifiedGarbage.Proof.Modes.RISCV64.Modes
meta import VerifiedGarbage.Proof.Modes.RISCV64.Seq
meta import VerifiedGarbage.Proof.Modes.RISCV64.SeqFinal
meta import VerifiedGarbage.Proof.Modes.Steps
meta import VerifiedGarbage.Spec.Idea.Cbc
meta import VerifiedGarbage.Spec.Idea.Cfb
meta import VerifiedGarbage.Spec.Idea.CfbFinal
meta import VerifiedGarbage.Spec.Idea.Contract
meta import VerifiedGarbage.Spec.Idea.Ofb
meta import VerifiedGarbage.Spec.Idea.OfbFinal
meta import VerifiedGarbage.TCB.RISCV64.Target

/-! ### `Idea.RISCV64.Invert`, which this module and modules that import it used -/

section

/-!
# IDEA decryption subkeys on RISC-V

Each decryption subkey is a copy, the negation or the inverse of an
encryption subkey (`invertKey_getD`, `Impl.Idea.invOp`), computed into
`t1` (`invWord_ok`; the inverse by a call of a loop of fifteen steps of
`t := (t ⊙ t) ⊙ a`, `inverseCall_ok`, `invLoop_ok`), as on PPC64LE, and
stored a byte at a time (`storeKey_ok`).
-/

@[expose] public section

namespace VG.Proof.Idea.RISCV64

open VG VG.RISCV64 VG.Impl.Idea.RISCV64 VG.Impl.Idea

/-- A byte written at offset `j` from `a`, read at offset `i`. -/
theorem write1_off (m : Mem) (a : Addr) (v : BitVec 8) {i j : Nat} (hi : i < 2 ^ 64)
    (hj : j < 2 ^ 64) :
    (m.write (a + BitVec.ofNat 64 j) 1 v) (a + BitVec.ofNat 64 i) =
      if i = j then v else m (a + BitVec.ofNat 64 i) := by
  have hd : ((a + BitVec.ofNat 64 i) - (a + BitVec.ofNat 64 j)).toNat = (i + 2 ^ 64 - j) % 2 ^ 64 := by
    rw [Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
    omega_using [hj]
  simp only [Mem.write, hd]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, show (i + 2 ^ 64 - i) % 2 ^ 64 = 0 by omega_using [], Nat.zero_lt_one,
      Nat.mul_zero]
    ext k hk
    simp
  · simp only [h, ↓reduceIte, ite_eq_right_iff]
    intro h'; omega

/-- The registers computing a decryption subkey writes. -/
abbrev invWrites : List Reg := [.a2, .a3, .a4] ++ linkRegs

theorem invStep_ok (t : State) (h2 : t.gpr .t2 = 65535) :
    WP isa (.block invStep) t fun t' =>
      t'.gpr .a4 = (Spec.Idea.mul (Spec.Idea.mul ((t.gpr .a4).setWidth 16) ((t.gpr .a4).setWidth 16))
        ((t.gpr .a3).setWidth 16)).setWidth 64 ∧
      t'.gpr .a2 = t.gpr .a2 - 1#64 ∧ t'.mem = t.mem ∧ Keep [.a2, .a4, .t0, .t1] t t' := by
  simp only [invStep, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (mov_ok .t1 .a4 t) fun u ⟨u1, um, ue⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mul_keep u ((ue.gpr (by decide)).trans h2) .a4 .a4) fun v ⟨v4, vm, ve⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mov_ok .t1 .a3 v) fun w ⟨w1, wm, we⟩ => ?_
  have e₃ : Keep [.a4, .t0, .t1] t w := ((ue.trans ve).trans we).mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (mul_keep w ((e₃.gpr (by decide)).trans h2) .a4 .a4) fun x ⟨x4, xm, xe⟩ => ?_
  have h5 : WP isa (.block [.addi .a2 .a2 (-1)]) x fun y =>
      y.gpr .a2 = x.gpr .a2 - 1#64 ∧ y.mem = x.mem ∧ Keep [.a2] x y := by
    refine WP.mono (WP.keep [.a2] (Q := fun y => y.gpr .a2 = x.gpr .a2 - 1#64 ∧ y.mem = x.mem) ?_
      (by decide) rfl) fun y ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩
    mrun
  refine WP.mono h5 fun y ⟨y2, ym, ye⟩ => ?_
  refine ⟨?_, ?_, by rw [ym, xm, wm, vm, um], ((e₃.trans xe).trans ye).mono (by decide)⟩
  · rw [ye.gpr (by decide), x4, we.gpr (by decide), v4, w1, u1, ue.gpr (by decide), setWidth_setWidth16,
      ve.gpr (by decide), ue.gpr (by decide)]
  · rw [y2, xe.gpr (by decide), e₃.gpr (by decide)]

/-- `c` steps remain: `a4` holds `chain a (15 - c)` in its low word. -/
structure InvLoop (a : Spec.Idea.Word) (t₀ : State) (c : Nat) (t : State) : Prop where
  pos : 1 ≤ c
  le : c ≤ 15
  a2 : t.gpr .a2 = BitVec.ofNat 64 c
  a3 : (t.gpr .a3).setWidth 16 = a
  a4 : (t.gpr .a4).setWidth 16 = chain a (15 - c)
  mask : t.gpr .t2 = 65535
  mem : t.mem = t₀.mem
  keep : Keep [.a2, .a4, .t0, .t1] t₀ t

theorem invLoop_ok (a : Spec.Idea.Word) (t₀ : State) (c : Nat) (t : State) (hi : InvLoop a t₀ c t) :
    WP isa (.loop (.block invStep) (.nonzero .a2)) t (fun t' =>
      t'.gpr .a4 = (Spec.Idea.inv a).setWidth 64 ∧ t'.mem = t₀.mem ∧
      Keep [.a2, .a4, .t0, .t1] t₀ t') := by
  refine WP.loop (M := isa) (InvLoop a t₀) (fun c t hi => ?_) c t hi
  refine WP.mono (invStep_ok t hi.mask) fun t' ⟨a4', a2', m', e'⟩ => ?_
  have hv : t'.gpr .a4 = (chain a (15 - c + 1)).setWidth 64 := by
    rw [a4', hi.a4, hi.a3]; rfl
  have hc : t.gpr .a2 - 1#64 = BitVec.ofNat 64 (c - 1) := by
    rw [hi.a2]
    apply BitVec.eq_of_toNat_eq
    have := hi.pos; have := hi.le
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_arith
  have keep' : Keep [.a2, .a4, .t0, .t1] t₀ t' := (hi.keep.trans e').mono (by decide)
  have := hi.pos; have := hi.le
  by_cases hlast : c = 1
  · subst hlast
    left
    refine ⟨?_, ?_, m'.trans hi.mem, keep'⟩
    · rw [Steps.eval_nonzero_ofNat _ _ (by omega_using []) (a2'.trans hc)]; rfl
    · rw [hv, show 15 - 1 + 1 = 15 from rfl, chain_inv]
  · right
    refine ⟨?_, c - 1, by omega_arith, by omega_arith, by omega_using [this], a2'.trans hc, ?_, ?_, ?_, m'.trans hi.mem, keep'⟩
    · rw [Steps.eval_nonzero_ofNat _ _ (by omega_using [this]) (a2'.trans hc)]
      simp only [Option.some.injEq, decide_eq_true_eq]
      omega_arith
    · rw [e'.gpr (by decide)]; exact hi.a3
    · rw [hv, setWidth_setWidth16, show 15 - c + 1 = 15 - (c - 1) by omega_arith]
    · rw [e'.gpr (by decide)]; exact hi.mask

/-- The inverse function: the ⊙-inverse of `a3`'s low word in `t1`, and the mask
in `t2`. -/
theorem inverseFn_ok (s : State) :
    WP isa inverseFn s fun t => (t.gpr .t1 = (Spec.Idea.inv ((s.gpr .a3).setWidth 16)).setWidth 64 ∧
      t.gpr .t2 = 65535 ∧ t.mem = s.mem) ∧ Keep [.a2, .a4, .t0, .t1, .t2] s t := by
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.t2] (setMask_ok s) (by decide) rfl) fun s₁ ⟨⟨h2₁, m₁⟩, e₁⟩ => ?_
  have h2 : WP isa (.block [mov .a4 .a3, .li .a2 15]) s₁ fun t₂ =>
      t₂.gpr .a4 = s₁.gpr .a3 ∧ t₂.gpr .a2 = 15 ∧ t₂.mem = s₁.mem ∧ Keep [.a2, .a4] s₁ t₂ := by
    refine WP.mono (WP.keep [.a2, .a4] (Q := fun t₂ =>
      t₂.gpr .a4 = s₁.gpr .a3 ∧ t₂.gpr .a2 = 15 ∧ t₂.mem = s₁.mem) ?_
      (by decide) rfl) fun u ⟨⟨a, b, c⟩, e⟩ => ⟨a, b, c, e⟩
    unfold mov
    mrun
    rfl
  refine WP.mono h2 fun t₂ ⟨a4₂, a2₂, m₂, e₂⟩ => ?_
  have a3₂ : t₂.gpr .a3 = s.gpr .a3 := (e₂.gpr (by decide)).trans (e₁.gpr (by decide))
  refine WP.seq (WP.mono (invLoop_ok ((s.gpr .a3).setWidth 16) t₂ 15 t₂ ⟨by decide, by decide, a2₂,
    by rw [a3₂], by rw [a4₂, e₁.gpr (by decide)]; rfl, (e₂.gpr (by decide)).trans h2₁, rfl, Keep.refl _ _⟩)
    fun t₃ ⟨a4₃, m₃, e₃⟩ => ?_)
  refine WP.mono (mov_ok .t1 .a4 t₃) fun t₄ ⟨v₄, m₄, e₄⟩ => ⟨⟨by rw [v₄, a4₃], ?_, by rw [m₄, m₃, m₂, m₁]⟩,
    (((e₁.trans e₂).trans e₃).trans e₄).mono (by decide)⟩
  rw [e₄.gpr (by decide), e₃.gpr (by decide), e₂.gpr (by decide), h2₁]

theorem inverseCall_ok (s : State) :
    WP isa (.call inverseName inverseFn) s fun t =>
      (t.gpr .t1 = (Spec.Idea.inv ((s.gpr .a3).setWidth 16)).setWidth 64 ∧ t.gpr .t2 = 65535 ∧
        t.mem = s.mem) ∧ Keep (linkRegs ++ ([.a2, .a4, .t0, .t1, .t2] : List Reg)) s t := by
  have h := WP.callKeep inverseName (by decide) (inverseFn_ok s.callEntry)
  rwa [State.callEntry_gpr s (by decide)] at h

theorem invWord_ok (z : Spec.Idea.Schedule) {n : Nat} (hn : n < 52) (t : State) (hz : KeyOk z t) :
    WP isa (invWord n) t (fun t' =>
      t'.gpr .t1 = ((Spec.Idea.invertKey z).getD n 0).setWidth 64 ∧ t'.gpr .t2 = 65535 ∧ t'.mem = t.mem ∧
      Keep invWrites t t') := by
  rw [invertKey_getD z hn]
  have hk := invOp_lt hn
  unfold invWord
  rcases hop : invOp n with ⟨op, k⟩
  rw [hop] at hk
  cases op with
  | copy =>
    exact WP.mono (loadKey_ok hz (r := .t1) (by decide) hk) fun t₁ ⟨v₁, m₁, e₁⟩ =>
      ⟨v₁, (e₁.gpr (by decide)).trans hz.mask, m₁, e₁.mono (by decide)⟩
  | neg =>
    rw [WP.block_append_iff]
    refine WP.mono (loadKey_ok hz (r := .a3) (by decide) hk) fun t₁ ⟨v₁, m₁, e₁⟩ => ?_
    have h2 : WP isa (.block [.li .t1 0, .sub .t1 .t1 .a3, .logic .and .t1 .t1 .t2]) t₁
        fun t₂ => t₂.gpr .t1 = (0 - t₁.gpr .a3) &&& 65535 ∧ t₂.mem = t₁.mem ∧ Keep [.t1] t₁ t₂ := by
      refine WP.mono (WP.keep [.t1] (Q := fun t₂ =>
        t₂.gpr .t1 = (0 - t₁.gpr .a3) &&& 65535 ∧ t₂.mem = t₁.mem) ?_ (by decide) rfl)
        fun u ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩
      mrun [(e₁.gpr (by decide)).trans hz.mask]
      rfl
    refine WP.mono h2 fun t₂ ⟨v₂, m₂, e₂⟩ => ⟨?_, (e₂.gpr (by decide)).trans
      ((e₁.gpr (by decide)).trans hz.mask), m₂.trans m₁, (e₁.trans e₂).mono (by decide)⟩
    rw [v₂, neg_mask, v₁, setWidth_setWidth16]; rfl
  | inv =>
    refine WP.seq (WP.mono (loadKey_ok hz (r := .a3) (by decide) hk) fun t₁ ⟨v₁, m₁, e₁⟩ => ?_)
    refine WP.mono (inverseCall_ok t₁) fun t₂ ⟨⟨v₂, h₂, m₂⟩, e₂⟩ =>
      ⟨?_, h₂, m₂.trans m₁, (e₁.trans e₂).mono (by decide)⟩
    rw [v₂, v₁, setWidth_setWidth16]; rfl

/-- A word's two bytes, as `storeKey` stores them, read back little-endian. -/
theorem join16 (x : BitVec 16) : (x.setWidth 64 >>> 8).setWidth 8 ++ (x.setWidth 64).setWidth 8 = x := by
  rw [hi8, lo8]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 8
  · simp only [h, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
  · simp only [h, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show i - 8 < 8 by omega_using [hi], decide_true, Bool.true_and, show 8 + (i - 8) = i by omega_using [h]]

/-- Decryption subkey `n` of `z`. -/
abbrev dk (z : Spec.Idea.Schedule) (n : Nat) : Spec.Idea.Word := (Spec.Idea.invertKey z).getD n 0

/-- The low 16 bits of `r` to subkey `k` of the schedule at `a1`. -/
theorem storeKey_ok {r : Reg} (hr : r ≠ .a1) (k : Nat) (hk : k < 52) (s : State)
    (h0 : InRegions s.wr (s.gpr .a1 + BitVec.ofNat 64 (2 * k)) 1)
    (h1 : InRegions s.wr (s.gpr .a1 + BitVec.ofNat 64 (2 * k + 1)) 1) :
    WP isa (.block (storeKey r k)) s fun t =>
      t.mem = (s.mem.write (s.gpr .a1 + BitVec.ofNat 64 (2 * k)) 1 ((s.gpr r).setWidth 8)).write
        (s.gpr .a1 + BitVec.ofNat 64 (2 * k + 1)) 1 ((s.gpr r >>> 8).setWidth 8) ∧
      Keep [r] s t := by
  refine WP.mono (WP.keep (c := .block (storeKey r k)) [r] (Q := fun t =>
      t.mem = (s.mem.write (s.gpr .a1 + BitVec.ofNat 64 (2 * k)) 1 ((s.gpr r).setWidth 8)).write
        (s.gpr .a1 + BitVec.ofNat 64 (2 * k + 1)) 1 ((s.gpr r >>> 8).setWidth 8)) ?_
      (by simp [writesOnly, Code.allInstrs_eq, instrs, storeKey, dstOf]) rfl)
    fun t ⟨h, hk⟩ => ⟨h, hk⟩
  unfold storeKey
  mrun [h0, h1, hr, Ne.symm hr, show 2 * k < 2048 by omega_using [hk], show 2 * k + 1 < 2048 by omega_using [hk]]

/-- What `vg_idea_invert_key` needs of its state: the encryption subkeys (104
bytes at `a0`) readable, the decryption subkeys (104 bytes at `a1`) writable,
apart. -/
structure InvPre (s : State) : Prop where
  sched : ⟨s.gpr .a0, 104⟩ ∈ s.rd ++ s.wr
  out : ⟨s.gpr .a1, 104⟩ ∈ s.wr
  sep : (⟨s.gpr .a0, 104⟩ : Region).Disjoint ⟨s.gpr .a1, 104⟩

/-- After `n` decryption subkeys, from the state `s₀` after the mask is set. -/
structure SInv (s₀ : State) (n : Nat) (t : State) : Prop where
  le : n ≤ 52
  keep : Keep invWrites s₀ t
  mask : t.gpr .t2 = 65535
  frame : Frame [⟨s₀.gpr .a1, 104⟩] s₀.mem t.mem
  words : ∀ i < n, t.mem (s₀.gpr .a1 + BitVec.ofNat 64 (2 * i + 1)) ++
    t.mem (s₀.gpr .a1 + BitVec.ofNat 64 (2 * i)) = dk (Spec.Idea.scheduleAt s₀.mem (s₀.gpr .a0)) i

theorem SInv.keyOk {s₀ t : State} {n : Nat} (hp : InvPre s₀) (hi : SInv s₀ n t) : KeyOk (Spec.Idea.scheduleAt s₀.mem (s₀.gpr .a0)) t := by
  have h0 : t.gpr .a0 = s₀.gpr .a0 := hi.keep.gpr (by decide)
  have h := keyOk_of t (by rw [h0, hi.keep.2.1, hi.keep.2.2]; exact hp.sched)
    hi.mask
  rwa [h0, scheduleAt_congr (frame_bytes hi.frame (by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact hp.sep) (by decide))] at h

theorem subkey_ok (s₀ : State) (hp : InvPre s₀) (n : Nat) (hn : n < 52)
    (t : State) (hi : SInv s₀ n t) {rest : Prog isa} {Q : State → Prop}
    (hrest : ∀ t', SInv s₀ (n + 1) t' → WP isa rest t' Q) :
    WP isa (.seq (invWord n) (.seq (.block (storeKey .t1 n)) rest)) t Q := by
  have hz := hi.keyOk hp
  apply WP.seq
  refine WP.mono (invWord_ok _ hn t hz) fun t₁ ⟨v₁, h₁, m₁, e₁⟩ => ?_
  apply WP.seq
  have e : Keep invWrites s₀ t₁ := (hi.keep.trans e₁).mono (by decide)
  have ha : t₁.gpr .a1 = s₀.gpr .a1 := e.gpr (by decide)
  have hw (o : Nat) (ho : o < 104) : InRegions t₁.wr (t₁.gpr .a1 + BitVec.ofNat 64 o) 1 := by
    rw [ha, e.2.2]
    exact ⟨_, hp.out, Offset.contains_base _ (by omega_using [ho]) (by omega_using [ho])⟩
  refine WP.mono (storeKey_ok (r := .t1) (by decide) n hn t₁ (hw _ (by omega_using [hn])) (hw _ (by omega_using [hn])))
    fun t₂ ⟨m₂, e₂⟩ => hrest t₂ ?_
  rw [ha, v₁] at m₂
  refine ⟨by omega_using [hn], (e.trans e₂).mono (by decide), (e₂.gpr (by decide)).trans h₁, ?_, fun i hin => ?_⟩
  · rw [m₂, m₁]
    have hc (o : Nat) (ho : o < 104) : (⟨s₀.gpr .a1, 104⟩ : Region).Contains
        (s₀.gpr .a1 + BitVec.ofNat 64 o) 1 := Offset.contains_base _ (by omega_using [ho]) (by omega_using [ho])
    exact (hi.frame.write (List.mem_singleton_self _) _ (hc _ (by omega_using [hn]))).write
      (List.mem_singleton_self _) _ (hc _ (by omega_using [hn]))
  · rw [m₂, write1_off _ _ _ (by omega_using [hn, hin]) (by omega_using [hn]), write1_off _ _ _ (by omega_using [hn, hin]) (by omega_using [hn]),
      write1_off _ _ _ (by omega_using [hn, hin]) (by omega_using [hn]), write1_off _ _ _ (by omega_using [hn, hin]) (by omega_using [hn]), m₁]
    by_cases he : i = n
    · subst he
      simp only [↓reduceIte, show ¬ (2 * i = 2 * i + 1) by omega_using []]
      exact join16 _
    · simp only [show ¬ (2 * i + 1 = 2 * n + 1) by omega_using [he], show ¬ (2 * i + 1 = 2 * n) by omega_using [],
        show ¬ (2 * i = 2 * n + 1) by omega_using [], show ¬ (2 * i = 2 * n) by omega_using [he], ↓reduceIte]
      exact hi.words i (by omega_using [hin, he])

/-- Decryption subkeys `n … n + k - 1`. -/
def subs (n k : Nat) : Prog isa :=
  (List.range' n k).foldr (fun n rest => .seq (invWord n) (.seq (.block (storeKey .t1 n)) rest))
    (.block [])

theorem subs_ok (s₀ : State) (hp : InvPre s₀) :
    ∀ k n, n + k = 52 → ∀ t, SInv s₀ n t → WP isa (subs n k) t (SInv s₀ 52)
  | 0, n, h, t, hi => by
    rw [Nat.add_zero] at h; subst h
    exact WP.block_nil hi
  | k + 1, n, h, t, hi => by
    simp only [subs, List.range'_succ, List.foldr_cons]
    exact subkey_ok s₀ hp n (by omega_using [h]) t hi fun t₁ h₁ => subs_ok s₀ hp k (n + 1) (by omega_using [h]) t₁ h₁

theorem invertKey_eq : invertKey = .seq (.block (mov .a5 .ra :: setMask)) (.seq (subs 0 52) (.block [mov .ra .a5])) := rfl

/-- `vg_idea_invert_key` on RISC-V. -/
def invertContract : Contract isa where
  pre s :=
    let sched : Region := ⟨s.gpr .a0, 104⟩
    let out : Region := ⟨s.gpr .a1, 104⟩
    s.rd = [sched] ∧ s.wr = [out] ∧ sched.Disjoint out
  post s s' := Spec.Idea.scheduleAt s'.mem (s.gpr .a1) =
    Spec.Idea.invertKey (Spec.Idea.scheduleAt s.mem (s.gpr .a0))
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.sp = s₂.sp

/-- The registers `invertKey` writes but `ra`, which it restores: temporaries and
argument registers. -/
abbrev invertWrites : List Reg := .a5 :: invWrites

theorem invert_wp (s : State) (hs : invertContract.pre s) :
    WP isa invertKey s fun t => invertContract.post s t ∧ Keep invertWrites s t ∧ t.gpr .ra = s.gpr .ra := by
  obtain ⟨hrd, hwr, hsep⟩ := hs
  rw [invertKey_eq]
  apply WP.seq
  have h1 : WP isa (.block ([mov .a5 .ra] ++ setMask)) s fun t => t.gpr .t2 = 65535 ∧ t.gpr .a5 = s.gpr .ra ∧
      t.mem = s.mem ∧ Keep [.a5, .t2] s t := by
    rw [WP.block_append_iff]
    refine WP.mono (mov_ok .a5 .ra s) fun t ⟨a5, m, e⟩ => ?_
    exact WP.mono (WP.keep [.t2] (setMask_ok t) (by decide) rfl) fun u ⟨⟨a, b⟩, c⟩ =>
      ⟨a, (c.gpr (by decide)).trans a5, b.trans m, e.trans c⟩
  refine WP.mono h1 fun s₁ ⟨h2₁, r₁, m₁, e₁⟩ => ?_
  have hp : InvPre s₁ := ⟨by rw [e₁.gpr (by decide), e₁.2.1, e₁.2.2, hrd]; simp,
    by rw [e₁.gpr (by decide), e₁.2.2, hwr]; simp,
    by rw [e₁.gpr (by decide), e₁.gpr (by decide)]; exact hsep⟩
  refine WP.seq (WP.mono (subs_ok s₁ hp 52 0 rfl s₁ ⟨by decide, Keep.refl _ _, h2₁, Frame.refl _ _,
    fun i hi => absurd hi (by omega_using [])⟩) fun s₂ hi => ?_)
  refine WP.mono (mov_ok .ra .a5 s₂) fun s' ⟨ra', m', e'⟩ => ⟨?_, ((e₁.trans hi.keep).trans e').mono (by decide),
    by rw [ra', hi.keep.gpr (by decide), r₁]⟩
  show Spec.Idea.scheduleAt s'.mem (s.gpr .a1) = _
  rw [m', ← e₁.gpr (show Reg.a1 ∉ [Reg.a5, Reg.t2] by decide), ← e₁.gpr (show Reg.a0 ∉ [Reg.a5, Reg.t2] by decide),
    ← m₁]
  apply Vector.ext
  intro n hn
  rw [← getD_lt _ 0 hn, ← getD_lt _ 0 hn, scheduleAt_getD _ _ hn]
  exact hi.words n hn

theorem invert_correct (s : State) (hs : invertContract.pre s) :
    ∃ t s', Exec isa invertKey s t s' ∧ abiPreserved s s' ∧ invertContract.post s s' := by
  obtain ⟨tr, s', he, hp, hk, hra⟩ := invert_wp s hs
  exact ⟨tr, s', he, ⟨fun r hr => hk.gpr (by revert r; decide), Exec.sp he, hra⟩, hp⟩

theorem invert_ct : ConstantTime isa invertContract.pre invertContract.pub invertKey := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1]) ?_ (by taint_decide)
  intro s₁ s₂ _ _ h
  refine ⟨h.2.2, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h.1
  · exact h.2.1

def invertSat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | _ => 0
  sp := 0x4000
  mem _ := 0
  rd := [⟨0x1000, 104⟩]
  wr := [⟨0x2000, 104⟩]

theorem invertKey_verified : Verified RISCV64.target invertKey
    (Spec.Idea.invertKeyContract RISCV64.abi) :=
  Verified.of_correct invert_correct invert_ct (by
    sig_implies [Spec.Idea.invertKeyContract, Spec.Idea.invertKeySig, Spec.Idea.invertKeyPost,
      RISCV64.abi, RISCV64.argRegs, invertContract] [invertSat] using invertSat)

end VG.Proof.Idea.RISCV64

end

end

/-!
# IDEA key expansion on RISC-V

`expandKey_verified`: `Impl.Idea.RISCV64.expandKey` meets the shared
contract. The key, as a 128-bit number, is loaded into `a2` (its high half)
and `a3` (`keyLoad_ok`); after `j` rotations by 25 bits (`rotate_ok`) bit `i`
of the pair is bit `i - 25 j` (modulo 128) of the key (`KInv`), which is
where `Impl.Idea.keyBit` puts the bits of subkeys `8j … 8j + 7`
(`expandKey_getLsbD`), and each is stored a byte at a time
(`expandSub_ok`).
-/

@[expose] public section

namespace VG.Proof.Idea.RISCV64

open VG VG.RISCV64 VG.Impl.Idea.RISCV64 VG.Impl.Idea VG.RISCV64.ByteLoad

/-! ## Bits -/

/-- Bit `8k + b` of eight bytes, the first most significant. -/
theorem append8_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) {k b : Nat} (hk : k < 8) (hb : b < 8) :
    (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7).getLsbD (8 * k + b) =
      ([b7, b6, b5, b4, b3, b2, b1, b0].getD k 0).getLsbD b := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega_using [hk]
  all_goals
    simp (disch := omega_arith) only [BitVec.getLsbD_append, ite_eq_left, ite_eq_right, List.getD_cons_zero,
      List.getD_cons_succ]
    congr 1
    omega_using []

theorem be64_getLsbD (m : Mem) (p : Addr) (off : Nat) {k b : Nat} (hk : k < 8) (hb : b < 8) :
    (be64 m p off).getLsbD (8 * k + b) = (m (p + BitVec.ofNat 64 (off + (7 - k)))).getLsbD b := by
  unfold be64
  rw [append8_getLsbD _ _ _ _ _ _ _ _ hk hb]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega_using [hk]
  all_goals rfl

/-- Bit `i` of the key at `p` as a 128-bit number. -/
theorem keyAt_getLsbD (m : Mem) (p : Addr) {i : Nat} (hi : i < 128) :
    (Spec.Idea.keyValue (Spec.Idea.keyAt m p)).getLsbD i =
      (m (p + BitVec.ofNat 64 (15 - i / 8))).getLsbD (i % 8) := by
  rw [keyValue_getLsbD _ hi, keyAt_getD _ _ (by omega_using [])]

/-- The bit of the key that is at bit `i` of the pair after `j` rotations. -/
def src (j i : Nat) : Nat := (i + 128 - 25 * j % 128) % 128

/-! ## The invariant -/

/-- After `j` rotations and `n` subkeys, from `s₀`: the pair holds the key
rotated, and the first `n` subkeys are stored. -/
structure KInv (s₀ : State) (j n : Nat) (t : State) : Prop where
  le : n ≤ 52
  keep : Keep [.a2, .a3, .t0, .t1] s₀ t
  hi : ∀ i < 64, (t.gpr .a2).getLsbD i =
    (Spec.Idea.keyValue (Spec.Idea.keyAt s₀.mem (s₀.gpr .a0))).getLsbD (src j (64 + i))
  lo : ∀ i < 64, (t.gpr .a3).getLsbD i =
    (Spec.Idea.keyValue (Spec.Idea.keyAt s₀.mem (s₀.gpr .a0))).getLsbD (src j i)
  frame : Frame [⟨s₀.gpr .a1, 104⟩] s₀.mem t.mem
  words : ∀ k < n, t.mem (s₀.gpr .a1 + BitVec.ofNat 64 (2 * k + 1)) ++
    t.mem (s₀.gpr .a1 + BitVec.ofNat 64 (2 * k)) =
      (Spec.Idea.expandKey (Spec.Idea.keyAt s₀.mem (s₀.gpr .a0))).getD k 0

/-- What `vg_idea_expand_key` needs of its state: the key (16 bytes at `a0`)
readable and the schedule (104 bytes at `a1`) writable. -/
structure KeyPre (s : State) : Prop where
  key : ⟨s.gpr .a0, 16⟩ ∈ s.rd ++ s.wr
  out : ⟨s.gpr .a1, 104⟩ ∈ s.wr

/-! ## The pieces -/

theorem keyLoad_ok (s : State) (hp : KeyPre s) :
    WP isa (.block (Impl.Words.RISCV64.loadBE64 .a2 .t0 .a0 0 ++
      Impl.Words.RISCV64.loadBE64 .a3 .t0 .a0 8)) s (KInv s 0 0) := by
  rw [WP.block_append_iff]
  have h0 : InRegions (s.rd ++ s.wr) (s.gpr .a0 + BitVec.ofNat 64 0) 8 :=
    ⟨_, hp.key, Offset.contains_base _ (by omega_using []) (by omega_using [])⟩
  refine WP.mono (loadBE64_ok (by decide) (by decide) (by decide) (by decide) h0) fun s₁ h₁ => ?_
  have e₁ : s₁.gpr .a0 = s.gpr .a0 ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    rw [h₁]; exact ⟨by simp [State.write], rfl, rfl⟩
  have h8 : InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .a0 + BitVec.ofNat 64 8) 8 := by
    rw [e₁.1, e₁.2.1, e₁.2.2]
    exact ⟨_, hp.key, Offset.contains_base _ (by omega_using []) (by omega_using [])⟩
  refine WP.mono (loadBE64_ok (by decide) (by decide) (by decide) (by decide) h8) fun s₂ h₂ => ?_
  subst h₂
  subst h₁
  have hk (i : Nat) (hi : i < 128) := keyAt_getLsbD s.mem (s.gpr .a0) hi
  refine ⟨by decide, ⟨fun r hr => ?_, rfl, rfl⟩, fun i hi => ?_, fun i hi => ?_, Frame.refl _ _,
    fun k hk => absurd hk (by omega_using [])⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [State.write, hr.1, hr.2.1, hr.2.2.1]
  · simp only [State.write, ite_eq_right (show Reg.a2 ≠ Reg.a3 by decide),
      ite_eq_right (show Reg.a2 ≠ Reg.t0 by decide), ite_true]
    have := be64_getLsbD s.mem (s.gpr .a0) 0 (k := i / 8) (b := i % 8) (by omega_using [hi]) (by omega_using [])
    rw [show 8 * (i / 8) + i % 8 = i by omega_using []] at this
    rw [this, show src 0 (64 + i) = 64 + i by simp only [src]; omega_using [hi], hk _ (by omega_using [hi]),
      show (64 + i) % 8 = i % 8 by omega_using [], show 15 - (64 + i) / 8 = 0 + (7 - i / 8) by omega_using []]
  · simp only [State.write, reduceCtorEq, ↓reduceIte]
    have := be64_getLsbD s.mem (s.gpr .a0) 8 (k := i / 8) (b := i % 8) (by omega_using [hi]) (by omega_using [])
    rw [show 8 * (i / 8) + i % 8 = i by omega_using []] at this
    rw [this, show src 0 i = i by simp only [src]; omega_using [hi], hk _ (by omega_using [hi]),
      show 15 - i / 8 = 8 + (7 - i / 8) by omega_using [hi]]

theorem rotate_ok (s₀ : State) (j n : Nat) (t : State) (hi : KInv s₀ j n t) :
    WP isa (.block rotate) t (KInv s₀ (j + 1) n) := by
  have h : WP isa (.block rotate) t fun u =>
      u.gpr .a2 = t.gpr .a2 <<< 25 ||| t.gpr .a3 >>> 39 ∧
      u.gpr .a3 = t.gpr .a3 <<< 25 ||| t.gpr .a2 >>> 39 ∧ u.mem = t.mem ∧
      Keep [.a2, .a3, .t0, .t1] t u := by
    refine WP.mono (WP.keep [.a2, .a3, .t0, .t1] (Q := fun u =>
      u.gpr .a2 = t.gpr .a2 <<< 25 ||| t.gpr .a3 >>> 39 ∧
      u.gpr .a3 = t.gpr .a3 <<< 25 ||| t.gpr .a2 >>> 39 ∧ u.mem = t.mem) ?_ (by decide) rfl)
      fun u ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩
    unfold rotate
    mrun
  refine WP.mono h fun u ⟨u2, u3, um, ue⟩ =>
    ⟨hi.le, (hi.keep.trans ue).mono (by decide), fun i hi' => ?_, fun i hi' => ?_,
      um ▸ hi.frame, fun k hk => um ▸ hi.words k hk⟩
  · rw [u2, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h25 : i < 25
    · simp only [h25, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or,
        show i < 64 from hi']
      rw [hi.lo _ (by omega_using [h25])]
      congr 1; simp only [src]; omega_using []
    · rw [BitVec.getLsbD_of_ge (t.gpr .a3) (39 + i) (by omega_using [h25])]
      simp only [h25, decide_false, Bool.not_false, Bool.and_true, Bool.or_false,
        show i < 64 from hi', decide_true, Bool.true_and]
      rw [hi.hi _ (by omega_using [hi'])]
      congr 1; simp only [src]; omega_using [h25]
  · rw [u3, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h25 : i < 25
    · simp only [h25, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or,
        show i < 64 from hi']
      rw [hi.hi _ (by omega_using [h25])]
      congr 1; simp only [src]; omega_using []
    · rw [BitVec.getLsbD_of_ge (t.gpr .a2) (39 + i) (by omega_using [h25])]
      simp only [h25, decide_false, Bool.not_false, Bool.and_true, Bool.or_false,
        show i < 64 from hi', decide_true, Bool.true_and]
      rw [hi.lo _ (by omega_using [hi'])]
      congr 1; simp only [src]; omega_using [h25]

/-- A 16-bit window, as `storeKey` stores it, read back little-endian. -/
theorem window_getLsbD (x : BitVec 64) {b : Nat} (hb : b < 16) :
    ((x >>> 8).setWidth 8 ++ x.setWidth 8).getLsbD b = x.getLsbD b := by
  rw [BitVec.getLsbD_append]
  by_cases h : b < 8
  · simp [h]
  · simp only [h, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show b - 8 < 8 by omega_using [hb], decide_true, Bool.true_and]
    congr 1; omega_using [h]

theorem expandSub_ok (s₀ : State) (hp : KeyPre s₀) (j i : Nat) (hi8 : i < 8) (hn : 8 * j + i < 52)
    (t : State) (hi : KInv s₀ j (8 * j + i) t) :
    WP isa (.block (expandSub j i)) t (KInv s₀ j (8 * j + i + 1)) := by
  have ha : t.gpr .a1 = s₀.gpr .a1 := hi.keep.gpr (by decide)
  have hw (o : Nat) (ho : o < 104) : InRegions t.wr (t.gpr .a1 + BitVec.ofNat 64 o) 1 := by
    rw [ha, hi.keep.2.2]
    exact ⟨_, hp.out, Offset.contains_base _ (by omega_using [ho]) (by omega_using [ho])⟩
  unfold expandSub
  rw [show ∀ (x : Instr) (l : List Instr), x :: l = [x] ++ l from fun _ _ => rfl,
    WP.block_append_iff]
  have hs : WP isa (.block [.shift .srl .d .t0 (half i) (16 * (3 - i % 4))]) t fun u =>
      u.gpr .t0 = t.gpr (half i) >>> (16 * (3 - i % 4)) ∧ u.mem = t.mem ∧ Keep [.t0] t u := by
    refine WP.mono (WP.keep (c := .block [.shift .srl .d .t0 (half i) (16 * (3 - i % 4))]) [.t0]
      (Q := fun u => u.gpr .t0 = t.gpr (half i) >>> (16 * (3 - i % 4)) ∧ u.mem = t.mem) ?_
      (by simp [writesOnly, Code.allInstrs_eq, instrs, dstOf]) rfl) fun u ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩
    mrun [show 16 * (3 - i % 4) < 64 by omega_using []]
  refine WP.mono hs fun u ⟨u0, um, ue⟩ => ?_
  have ua : u.gpr .a1 = t.gpr .a1 := ue.gpr (by decide)
  refine WP.mono (storeKey_ok (r := .t0) (by decide) (8 * j + i) hn u
    (by rw [ua, ue.2.2]; exact hw _ (by omega_using [hn])) (by rw [ua, ue.2.2]; exact hw _ (by omega_using [hn])))
    fun v ⟨vm, ve⟩ => ?_
  rw [ua, ha, u0, um] at vm
  refine ⟨by omega_using [hn], ((hi.keep.trans ue).trans ve).mono (by decide), fun b hb => ?_, fun b hb => ?_,
    ?_, fun k hk => ?_⟩
  · rw [ve.gpr (by decide), ue.gpr (by decide)]; exact hi.hi b hb
  · rw [ve.gpr (by decide), ue.gpr (by decide)]; exact hi.lo b hb
  · rw [vm]
    have hc (o : Nat) (ho : o < 104) : (⟨s₀.gpr .a1, 104⟩ : Region).Contains
        (s₀.gpr .a1 + BitVec.ofNat 64 o) 1 := Offset.contains_base _ (by omega_using [ho]) (by omega_using [ho])
    exact (hi.frame.write (List.mem_singleton_self _) _ (hc _ (by omega_using [hn]))).write
      (List.mem_singleton_self _) _ (hc _ (by omega_using [hn]))
  · rw [vm, write1_off _ _ _ (by omega_using [hn, hk]) (by omega_using [hn]), write1_off _ _ _ (by omega_using [hn, hk]) (by omega_using [hn]),
      write1_off _ _ _ (by omega_using [hn, hk]) (by omega_using [hn]), write1_off _ _ _ (by omega_using [hn, hk]) (by omega_using [hn])]
    by_cases he : k = 8 * j + i
    · subst he
      simp only [↓reduceIte, show ¬ (2 * (8 * j + i) = 2 * (8 * j + i) + 1) by omega_using []]
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      rw [window_getLsbD _ hb, BitVec.getLsbD_ushiftRight, expandKey_getLsbD _ (by omega_using [hn]) hb]
      unfold half
      by_cases h4 : i < 4
      · rw [ite_eq_left h4, hi.hi _ (by omega_using [hb]), show i % 4 = i by omega_using [h4]]
        congr 1; simp only [src, keyBit, show (8 * j + i) / 8 = j by omega_using [hi8],
          show (8 * j + i) % 8 = i by omega_using [hi8]]; omega_using [h4]
      · rw [ite_eq_right h4, hi.lo _ (by omega_using [hb]), show i % 4 = i - 4 by omega_using [hi8, h4]]
        congr 1; simp only [src, keyBit, show (8 * j + i) / 8 = j by omega_using [hi8],
          show (8 * j + i) % 8 = i by omega_using [hi8]]; omega_using [h4]
    · simp only [show ¬ (2 * k + 1 = 2 * (8 * j + i) + 1) by omega_using [he],
        show ¬ (2 * k + 1 = 2 * (8 * j + i)) by omega_using [], show ¬ (2 * k = 2 * (8 * j + i) + 1) by omega_using [],
        show ¬ (2 * k = 2 * (8 * j + i)) by omega_using [he], ↓reduceIte]
      exact hi.words k (by omega_using [hk, he])

/-- The subkeys `8j … 8j + c - 1`. -/
theorem expandSubs_ok (s₀ : State) (hp : KeyPre s₀) (j : Nat) :
    ∀ c ≤ 8, 8 * j + c ≤ 52 → ∀ t, KInv s₀ j (8 * j) t →
      WP isa (.block ((List.range c).flatMap (expandSub j))) t (KInv s₀ j (8 * j + c))
  | 0, _, _, t, hi => WP.block_nil hi
  | c + 1, hc, hj, t, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    exact WP.mono (expandSubs_ok s₀ hp j c (by omega_using [hc]) (by omega_using [hj]) t hi) fun u hu =>
      expandSub_ok s₀ hp j c (by omega_using [hc]) (by omega_using [hj]) u hu

theorem expandGroup_ok (s₀ : State) (hp : KeyPre s₀) (j : Nat) (hj : j ≤ 6) (t : State)
    (hi : KInv s₀ j (8 * j) t) :
    WP isa (.block (expandGroup j)) t (KInv s₀ j (min (8 * j + 8) 52)) := by
  unfold expandGroup
  by_cases h6 : j < 6
  · rw [ite_eq_left h6, show min (8 * j + 8) 52 = 8 * j + 8 by omega_using [h6]]
    exact expandSubs_ok s₀ hp j 8 (by decide) (by omega_using [h6]) t hi
  · rw [ite_eq_right h6, show min (8 * j + 8) 52 = 8 * j + 4 by omega_using [hj, h6]]
    exact expandSubs_ok s₀ hp j 4 (by decide) (by omega_using [hj]) t hi

theorem groups_ok (s₀ : State) (hp : KeyPre s₀) :
    ∀ c ≤ 6, ∀ t, KInv s₀ 0 8 t →
      WP isa (.block ((List.range c).flatMap fun j => rotate ++ expandGroup (j + 1))) t
        (KInv s₀ c (min (8 * c + 8) 52))
  | 0, _, t, hi => WP.block_nil hi
  | c + 1, hc, t, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (groups_ok s₀ hp c (by omega_using [hc]) t hi) fun u hu => ?_
    rw [WP.block_append_iff]
    refine WP.mono (rotate_ok s₀ c _ u hu) fun v hv => ?_
    rw [show min (8 * c + 8) 52 = 8 * (c + 1) by omega_using [hc]] at hv
    exact expandGroup_ok s₀ hp (c + 1) (by omega_using [hc]) v hv

/-! ## The function -/

/-- `vg_idea_expand_key` on RISC-V. -/
def expandContract : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .a0, 16⟩
    let out : Region := ⟨s.gpr .a1, 104⟩
    s.rd = [key] ∧ s.wr = [out] ∧ key.Disjoint out
  post s s' := Spec.Idea.scheduleAt s'.mem (s.gpr .a1) =
    Spec.Idea.expandKey (Spec.Idea.keyAt s.mem (s.gpr .a0))
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.sp = s₂.sp

theorem expandKey_eq : expandKey = .block ((Impl.Words.RISCV64.loadBE64 .a2 .t0 .a0 0 ++
    Impl.Words.RISCV64.loadBE64 .a3 .t0 .a0 8) ++ (expandGroup 0 ++
    (List.range 6).flatMap fun j => rotate ++ expandGroup (j + 1))) := by
  simp only [expandKey, List.append_assoc]

theorem expand_wp (s : State) (hs : expandContract.pre s) :
    WP isa expandKey s (expandContract.post s) := by
  obtain ⟨hrd, hwr, _⟩ := hs
  have hp : KeyPre s := ⟨by rw [hrd, hwr]; simp, by rw [hwr]; simp⟩
  rw [expandKey_eq, WP.block_append_iff]
  refine WP.mono (keyLoad_ok s hp) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (expandGroup_ok s hp 0 (by decide) s₁ h₁) fun s₂ h₂ => ?_
  refine WP.mono (groups_ok s hp 6 (by decide) s₂ h₂) fun s' hi => ?_
  show Spec.Idea.scheduleAt s'.mem (s.gpr .a1) = _
  apply Vector.ext
  intro n hn
  rw [← getD_lt _ 0 hn, ← getD_lt _ 0 hn, scheduleAt_getD _ _ hn]
  exact hi.words n (by omega_using [hn])

/-- The registers `expandKey` writes. -/
abbrev expandWrites : List Reg := [.a2, .a3, .t0, .t1]

theorem expand_correct (s : State) (hs : expandContract.pre s) :
    ∃ t s', Exec isa expandKey s t s' ∧ abiPreserved s s' ∧ expandContract.post s s' := by
  obtain ⟨tr, s', he, ⟨hp, hk⟩⟩ :=
    WP.keep expandWrites (expand_wp s hs) (by lit_decide) (by lit_decide)
  exact ⟨tr, s', he, abiPreserved_of_keep he hk (by decide) (by decide), hp⟩

theorem expand_ct : ConstantTime isa expandContract.pre expandContract.pub expandKey := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1]) ?_ (by taint_decide)
  intro s₁ s₂ _ _ h
  refine ⟨h.2.2, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h.1
  · exact h.2.1

def expandSat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | _ => 0
  sp := 0x4000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 104⟩]

theorem expandKey_verified : Verified RISCV64.target expandKey
    (Spec.Idea.expandKeyContract RISCV64.abi) :=
  Verified.of_correct expand_correct expand_ct (by
    sig_implies [Spec.Idea.expandKeyContract, Spec.Idea.expandKeySig, Spec.Idea.expandKeyPost,
      RISCV64.abi, RISCV64.argRegs, expandContract] [expandSat] using expandSat)

end VG.Proof.Idea.RISCV64

end

/-! ### `Idea.RISCV64.FbFinalVerified`, which only this module used -/

section

/-! ### `Idea.RISCV64.ModesVerified`, which this module and modules that import it used -/

section

/-! ### `Idea.RISCV64.ModeCore`, which only this module used -/

section

/-!
# IDEA's core for the modes on RISC-V

`coreSpec`: IDEA's core (`Impl.Idea.RISCV64.core`) meets what the modes need
of a core (`Proof.Modes.RISCV64.CoreSpec`), with the key a schedule of
subkeys, read in place through `a0`, its cipher `Spec.Idea.cipher`, as on
PPC64LE. The schedule is readable and apart from the regions the mode
writes (`KeyArgs`), and from the frame (`Ready`), so nothing the mode or
the core writes changes it. The core calls the block function on its buffer
(`cryptFn_ok`), with the return address kept in the frame (`sharedCall_wp`).
-/

@[expose] public section

namespace VG.Proof.Idea.RISCV64.Mode

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Idea.RISCV64
open VG.Impl.Modes.RISCV64 (sb)
open VG.Proof.Modes.RISCV64 (coreRegion blkAddr slotA CoreSpec Layout ScrIn kept)

/-- The schedule. -/
abbrev keyR (s : State) : Region := ⟨s.gpr .a0, 104⟩

/-- The schedule at `a0` is `k`, readable, and apart from the regions `rs`. -/
def KeyArgs (s : State) (rs : List Region) (k : Spec.Idea.Schedule) : Prop :=
  Spec.Idea.scheduleAt s.mem (s.gpr .a0) = k ∧ keyR s ∈ s.rd ++ s.wr ∧ ∀ r ∈ rs, (keyR s).Disjoint r

/-- The key's arguments, apart from the frame at `B` too. -/
def Ready (s : State) (B : Addr) (ws : List Region) (k : Spec.Idea.Schedule) : Prop :=
  KeyArgs s ws k ∧ (keyR s).Disjoint ⟨B, 8 * 10⟩

theorem keyArgs_congr {s s' : State} {rs : List Region} {k : Spec.Idea.Schedule} (h : KeyArgs s rs k)
    (e : s'.gpr .a0 = s.gpr .a0) (hrd : s'.rd = s.rd) (hwr : ∃ ws, s'.wr = ws ++ s.wr)
    (hf : Frame rs s.mem s'.mem) : KeyArgs s' rs k := by
  obtain ⟨hk, hin, hd⟩ := h
  obtain ⟨ws, hw⟩ := hwr
  refine ⟨?_, ?_, by rw [keyR, e]; exact hd⟩
  · rw [e, Proof.Idea.scheduleAt_frame hf hd, hk]
  · rw [hrd, hw, keyR, e]
    rcases List.mem_append.mp hin with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_right _ h)

theorem ready_frame {s s' : State} {B : Addr} {ws : List Region} {k : Spec.Idea.Schedule}
    {rs : List Region} (h : Ready s B ws k) (e : s'.gpr .a0 = s.gpr .a0) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hf : Frame rs s.mem s'.mem) (hs : ∀ r ∈ rs, ∃ r' ∈ ws, Region.Sub r r') :
    Ready s' B ws k := by
  obtain ⟨⟨hk, hin, hd⟩, hB⟩ := h
  have hd' : ∀ r ∈ rs, (keyR s).Disjoint r := fun r hr => by
    obtain ⟨r', hr', hsub⟩ := hs r hr
    exact (hd r' hr').sub_right hsub
  refine ⟨⟨?_, by rw [hrd, hwr, keyR, e]; exact hin, by rw [keyR, e]; exact hd⟩, by rw [keyR, e]; exact hB⟩
  rw [e, Proof.Idea.scheduleAt_frame hf hd', hk]

theorem inlineLayout : Layout inlineCore :=
  ⟨by decide, .inl rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem layout : Layout core :=
  ⟨by decide, .inl rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem prepare_wp {s : State} {B : Addr} {rs : List Region} {k : Spec.Idea.Schedule}
    (hB : s.gpr sb = B) (_hS : ScrIn s B core.total) (hm : (⟨B, 8 * core.total⟩ : Region) ∈ rs)
    (hk : KeyArgs s rs k) :
    WP isa core.prepare s fun s' => Ready s' B rs k ∧ s'.gpr sb = B ∧
      (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ Frame [coreRegion core B] s.mem s'.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr :=
  WP.block_nil ⟨⟨hk, hk.2.2 _ hm⟩, hB, fun _ _ => rfl, Frame.refl _ _, rfl, rfl⟩

/-- The kept registers are none the block function writes. -/
theorem kept_apart : ∀ r ∈ kept, r ∉ fnWrites := by decide

theorem crypt_wp {s : State} {B : Addr} {ws : List Region} {k : Spec.Idea.Schedule}
    (hB : s.gpr sb = B) (hS : ScrIn s B core.total) (hR : Ready s B ws k) :
    WP isa core.crypt s fun s' => s'.gpr sb = B ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      Ready s' B ws k ∧ Frame [coreRegion core B] s.mem s'.mem ∧
      (∀ j < core.G, Spec.Aes.bytesAt s'.mem (blkAddr core B j) (4 * core.bw) =
        Spec.Idea.cipher k (Spec.Aes.bytesAt s.mem (blkAddr core B j) (4 * core.bw))) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hfit : B.toNat + 8 * 10 ≤ 2 ^ 64 := hS.fit
  have hW : (⟨B, 8 * 10⟩ : Region) ∈ s.wr := hS.whole (by decide)
  obtain ⟨⟨hk, hin, hd⟩, hkB⟩ := hR
  have hc (i : Nat) (hi : i < 8) : (⟨B, 8 * 10⟩ : Region).Contains
      (B + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) 1 := by
    rw [Offset.add_add]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  have hbuf : (keyR s).Disjoint ⟨B + BitVec.ofNat 64 48, 8⟩ :=
    hkB.sub_right (Offset.sub_base B (by omega_using []))
  -- The buffer's address.
  refine WP.seq (wp_addi (by decide) fun s₁ u₁ => WP.block_nil ?_)
  have B₁ : s₁.gpr sb = B := (u₁.other _ (by decide)).trans hB
  have a1₁ : s₁.gpr .a1 = B + BitVec.ofNat 64 48 := by rw [u₁.gpr, hB]; rfl
  -- The call.
  refine WP.mono (Proof.Modes.RISCV64.sharedCall_wp inlineLayout (by decide) B₁ (hS.congr u₁.wr)
    (P := fun t u => u.gpr .a0 = t.gpr .a0 ∧ Frame [⟨B + BitVec.ofNat 64 48, 8⟩] t.mem u.mem ∧
      Spec.Idea.blockAt u.mem (B + BitVec.ofNat 64 48) =
        Spec.Idea.cryptBlock k (Spec.Idea.blockAt t.mem (B + BitVec.ofNat 64 48)))
    fun t hi => ?_) ?_
  · have a0t : t.gpr .a0 = s.gpr .a0 := (hi.args _ (by decide)).trans (u₁.other _ (by decide))
    have hkt : Spec.Idea.scheduleAt t.mem (t.gpr .a0) = k := by
      rw [a0t, Proof.Idea.scheduleAt_frame (u₁.mem ▸ hi.frame) (fun r hr => ?_), hk]
      simp only [List.mem_singleton] at hr; subst hr
      exact hkB.sub_right (Offset.sub_base B (by decide))
    refine WP.mono (cryptFn_ok t ((hi.args _ (by decide)).trans a1₁)
      (fun i hi' => by rw [hi.rd, hi.wr, u₁.rd, u₁.wr]; exact ⟨_, List.mem_append_right _ hW, hc i hi'⟩)
      (fun i hi' => by rw [hi.wr, u₁.wr]; exact ⟨_, hW, hc i hi'⟩)
      (by rw [a0t, hi.rd, hi.wr, u₁.rd, u₁.wr]; exact hin)) fun u ⟨b, f, e⟩ => ?_
    rw [hkt] at b
    refine ⟨fun r hr => e.gpr (kept_apart r hr), f.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩, e.2.1, e.2.2,
      e.gpr (by decide), f, b⟩
    simp only [List.mem_singleton] at hr; subst hr
    exact Region.sub_prefix (by decide)
  · intro v ⟨t, u, hi, ku, _, rdu, wru, ⟨a0u, fu, b⟩, hv⟩
    have a0v : v.gpr .a0 = s.gpr .a0 := (hv.regs _ (by decide) (by decide)).trans
      (a0u.trans ((hi.args _ (by decide)).trans (u₁.other _ (by decide))))
    have ft : Frame [⟨slotA B 8, 8⟩] s.mem t.mem := u₁.mem ▸ hi.frame
    have fv : Frame [⟨slotA B 8, 8⟩, ⟨B + BitVec.ofNat 64 48, 8⟩] s.mem v.mem := by
      rw [hv.mem]
      exact (ft.sub fun r hr => ⟨r, by simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self, fun _ h => h⟩).trans
        (fu.sub fun r hr => ⟨r, List.mem_cons_of_mem _ hr, fun _ h => h⟩)
    have hB0 : blkAddr core B 0 = B + BitVec.ofNat 64 48 := by simp [blkAddr, slotA, core, inlineCore, bufSlot]
    refine ⟨((hv.kept hi ku) _ (by decide)).trans B₁, fun r hr => ((hv.kept hi ku) r hr).trans
        (u₁.other r (by intro e; subst e; exact absurd hr (by decide))),
      ⟨⟨?_, by rw [hv.rd, hv.wr, u₁.rd, u₁.wr, keyR, a0v]; exact hin, by rw [keyR, a0v]; exact hd⟩,
        by rw [keyR, a0v]; exact hkB⟩,
      fv.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩, fun j hj => ?_, hv.rd.trans u₁.rd, hv.wr.trans u₁.wr⟩
    · rw [a0v, Proof.Idea.scheduleAt_frame fv fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hkB.sub_right (Offset.sub_base B (by decide))
        · exact hbuf, hk]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.sub B (by decide) (by decide)
      · exact Region.sub_prefix (by decide)
    · obtain rfl : j = 0 := by have : j < 1 := hj; omega_using [this]
      have ht : Spec.Idea.blockAt t.mem (B + BitVec.ofNat 64 48) =
          Spec.Idea.blockAt s.mem (B + BitVec.ofNat 64 48) :=
        blockAt_congr (frame_bytes ft (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint B (.inl (by decide)) (by decide) (by omega_arith)) (by decide))
      rw [show 4 * core.bw = 8 from rfl, hB0, Proof.Idea.bytesAt_eq, hv.mem, b, ht, Proof.Idea.cipher_bytes]

/-- IDEA's core meets what the modes need. -/
def coreSpec : CoreSpec core where
  Key := Spec.Idea.Schedule
  cipher := Spec.Idea.cipher
  KeyArgs := KeyArgs
  Ready := Ready
  cipher_len _ _ := by simp [Spec.Idea.cipher, core, inlineCore]
  layout := layout
  keyArgs_congr h e r w _ f := keyArgs_congr h e.a0 r w f
  ready_frame h e r w _ f hs _ := ready_frame h e.a0 r w f hs
  prepare_wp := prepare_wp
  crypt_wp := crypt_wp

end VG.Proof.Idea.RISCV64.Mode

end

end

/-! ### `Idea.RISCV64.ModesConstantTime`, which only this module used -/

section

/-!
# Constant-time IDEA modes on RISC-V

Only the pointers and the count (`a0`–`a3`) and the stack pointer are
public. The modes keep their state in `s1`–`s4`, which the block code never
writes, and zero the frame through `t3`, a copy of its base made before the
caller's `s1`–`s4` come back from memory.
-/

@[expose] public section

namespace VG.Proof.Idea.RISCV64

open VG VG.RISCV64 VG.Impl.Idea.RISCV64

/-- The modes' public arguments: the stack pointer and `a0`–`a3`. -/
def modePub (s₁ s₂ : State) : Prop :=
  s₁.sp = s₂.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2, .a3], s₁.gpr r = s₂.gpr r

theorem modes_ofRegs (s₁ s₂ : State) (h : modePub s₁ s₂) :
    taint.Agree (Taint.ofRegs [.a0, .a1, .a2, .a3]) s₁ s₂ :=
  ⟨h.1, fun r hr => h.2 r (Taint.mem_ofRegs.mp hr)⟩

theorem cbcEncryptChained_constantTime (pre : State → Prop) :
    ConstantTime isa pre modePub cbcEncryptChained :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ hp => modes_ofRegs _ _ hp) (by taint_decide)

theorem cbcDecryptChained_constantTime (pre : State → Prop) :
    ConstantTime isa pre modePub cbcDecryptChained :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ hp => modes_ofRegs _ _ hp) (by taint_decide)

theorem ofb_constantTime (pre : State → Prop) : ConstantTime isa pre modePub ofb :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ hp => modes_ofRegs _ _ hp) (by taint_decide)

theorem cfbEncrypt_constantTime (pre : State → Prop) : ConstantTime isa pre modePub cfbEncrypt :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ hp => modes_ofRegs _ _ hp) (by taint_decide)

theorem cfbDecrypt_constantTime (pre : State → Prop) : ConstantTime isa pre modePub cfbDecrypt :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ hp => modes_ofRegs _ _ hp) (by taint_decide)

end VG.Proof.Idea.RISCV64

end

end

/-!
# IDEA's modes on RISC-V meet their contracts

`cbcEncryptChained_verified`, `ofb_verified`, … : the modes of
`Proof/Modes/RISCV64/` over IDEA's core (`Mode.coreSpec`) meet the shared
contracts, with `stack := 80`: the mode's frame of 10 slots below the stack
pointer, which it zeroes before returning. The proofs are written against
`modeContract`, which states the frame.
-/

@[expose] public section

namespace VG.Proof.Idea.RISCV64.Modes

open VG VG.RISCV64 VG.Impl.Idea.RISCV64 VG.Impl.Modes
open VG.Proof.Modes.RISCV64 (SeqPre ivR scrRegion Fb)
open VG.Proof.Idea.RISCV64.Mode (coreSpec KeyArgs layout)
open VG.Proof.Idea.RISCV64 (modePub)

/-- The frame's bytes. -/
abbrev frameBytes : Nat := 80

/-- IDEA under the subkeys at `a0`. -/
abbrev ciph (s : State) : Spec.Cbc.Cipher :=
  Spec.Idea.cipher (Spec.Idea.scheduleAt s.mem (s.gpr .a0))
/-- The chaining value. -/
abbrev ivAt (m : Mem) (s : State) : List Byte := Spec.Aes.bytesAt m (s.gpr .a1) 8
/-- The data, in blocks. -/
abbrev dataAt (m : Mem) (s : State) : List (List Byte) :=
  Spec.Idea.cbcBlocksAt m (s.gpr .a2) (s.gpr .a3).toNat

/-- The functions' postconditions. -/
def cbcEncPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cbc.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (Spec.Cbc.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s))
def cbcDecPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cbc.decrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (dataAt s.mem s)
def ofbPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Ofb.crypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Ofb.next (ciph s) (ivAt s.mem s) (s.gpr .a3).toNat
def cfbEncPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cfb.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (Spec.Cfb.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s))
def cfbDecPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cfb.decrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (dataAt s.mem s)

/-- A mode's function on RISC-V, with its frame below the stack pointer,
and the postcondition `post`. -/
def modeContract (post : State → State → Prop) : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .a0, 104⟩
    let iv : Region := ⟨s.gpr .a1, 8⟩
    let data : Region := ⟨s.gpr .a2, 8 * (s.gpr .a3).toNat⟩
    let stack : Region := ⟨s.sp - frameBytes, frameBytes⟩
    s.rd = [key] ∧ s.wr = [iv, data] ∧
      key.Disjoint iv ∧ key.Disjoint data ∧ iv.Disjoint data ∧
      (s.gpr .a1).toNat + 8 ≤ 2 ^ 64 ∧ (s.gpr .a2).toNat + 8 * (s.gpr .a3).toNat ≤ 2 ^ 64 ∧
      s.sp.toNat % 16 = 0 ∧ frameBytes ≤ s.sp.toNat ∧ stack.Disjoint key ∧ stack.Disjoint iv ∧
      stack.Disjoint data
  post := post
  pub := modePub

/-- `modeContract`'s precondition gives the modes'. -/
theorem seqPre_of {post : State → State → Prop} {M : Mode} (hstep : M.step = 8) {s : State}
    (h : (modeContract post).pre s) : SeqPre core M s := by
  obtain ⟨-, hwr, -, -, dVD, fV, fD, al, sp, -, dSV, dSD⟩ := h
  have e8 : 4 * core.bw = 8 := rfl
  have eS : scrRegion core (Fb s core) = ⟨s.sp - frameBytes, frameBytes⟩ := rfl
  have eV : ivR s core = ⟨s.gpr .a1, 8⟩ := rfl
  refine ⟨al, sp, by rw [eV, hwr]; simp, fun _ => by rw [eV, hwr]; simp, by rw [e8]; exact fV,
    by rw [hwr, hstep]; simp, by rw [hstep]; exact fD, by rw [hstep, eS]; exact dSD.symm,
    by rw [eV, eS]; exact dSV.symm, fun _ => by rw [eV, hstep]; exact dVD, ⟨by omega_using [hstep], by rw [e8]; omega_using [hstep]⟩,
    layout⟩

theorem keyArgs_of {post : State → State → Prop} {M : Mode} (hstep : M.step = 8) {s : State}
    (h : (modeContract post).pre s) :
    KeyArgs s (Proof.Modes.RISCV64.wrs0 core M s) (Spec.Idea.scheduleAt s.mem (s.gpr .a0)) := by
  obtain ⟨hrd, -, -, dKD, -, -, -, -, -, dSK, -, -⟩ := h
  refine ⟨rfl, by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _), fun r hr => ?_⟩
  simp only [Proof.Modes.RISCV64.wrs0, Proof.Modes.RISCV64.wrs, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl
  · show (Region.mk (s.gpr .a0) 104).Disjoint ⟨s.gpr .a2, M.step * (s.gpr .a3).toNat⟩
    rw [hstep]; exact dKD
  · exact dSK.symm

/-- The data in blocks, as the modes' steps. -/
theorem cbcBlocksAt_eq (m : Mem) (p : Addr) (n : Nat) :
    Spec.Idea.cbcBlocksAt m p n = Proof.Modes.chunksAt 8 m p n := by
  simp only [Spec.Idea.cbcBlocksAt, Spec.Idea.blocksAt, Proof.Modes.chunksAt, List.map_map]
  exact List.map_congr_left fun i _ => (Proof.Idea.bytesAt_eq m _).symm

/-! ## Correctness -/

theorem cbcEncryptChained_correct (s : State) (hs : (modeContract cbcEncPost).pre s) :
    ∃ t s', Exec isa cbcEncryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract cbcEncPost).post s s' :=
  WP.mono (Proof.Modes.RISCV64.cbcEncChained_wp coreSpec
    (seqPre_of (M := Mode.cbcEncChained 2) rfl hs) (keyArgs_of (M := Mode.cbcEncChained 2) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => ⟨h1, by rw [dataAt, dataAt, cbcBlocksAt_eq, cbcBlocksAt_eq]; exact h2,
      by rw [dataAt, cbcBlocksAt_eq]; exact h3⟩

theorem cbcDecryptChained_correct (s : State) (hs : (modeContract cbcDecPost).pre s) :
    ∃ t s', Exec isa cbcDecryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract cbcDecPost).post s s' :=
  WP.mono (Proof.Modes.RISCV64.cbcDecChained_wp coreSpec
    (seqPre_of (M := Mode.cbcDecChained 2) rfl hs) (keyArgs_of (M := Mode.cbcDecChained 2) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => ⟨h1, by rw [dataAt, dataAt, cbcBlocksAt_eq, cbcBlocksAt_eq]; exact h2,
      by rw [dataAt, cbcBlocksAt_eq]; exact h3⟩

theorem ofb_correct (s : State) (hs : (modeContract ofbPost).pre s) :
    ∃ t s', Exec isa ofb s t s' ∧ abiPreserved s s' ∧ (modeContract ofbPost).post s s' :=
  WP.mono (Proof.Modes.RISCV64.ofb_wp coreSpec
    (seqPre_of (M := Mode.ofb 2) rfl hs) (keyArgs_of (M := Mode.ofb 2) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => ⟨h1, by rw [dataAt, dataAt, cbcBlocksAt_eq, cbcBlocksAt_eq]; exact h2, h3⟩

theorem cfbEncrypt_correct (s : State) (hs : (modeContract cfbEncPost).pre s) :
    ∃ t s', Exec isa cfbEncrypt s t s' ∧ abiPreserved s s' ∧ (modeContract cfbEncPost).post s s' :=
  WP.mono (Proof.Modes.RISCV64.cfbEnc_wp coreSpec
    (seqPre_of (M := Mode.cfbEnc 2) rfl hs) (keyArgs_of (M := Mode.cfbEnc 2) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => ⟨h1, by rw [dataAt, dataAt, cbcBlocksAt_eq, cbcBlocksAt_eq]; exact h2,
      by rw [dataAt, cbcBlocksAt_eq]; exact h3⟩

theorem cfbDecrypt_correct (s : State) (hs : (modeContract cfbDecPost).pre s) :
    ∃ t s', Exec isa cfbDecrypt s t s' ∧ abiPreserved s s' ∧ (modeContract cfbDecPost).post s s' :=
  WP.mono (Proof.Modes.RISCV64.cfbDec_wp coreSpec
    (seqPre_of (M := Mode.cfbDec 2) rfl hs) (keyArgs_of (M := Mode.cfbDec 2) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => ⟨h1, by rw [dataAt, dataAt, cbcBlocksAt_eq, cbcBlocksAt_eq]; exact h2,
      by rw [dataAt, cbcBlocksAt_eq]; exact h3⟩

/-! ## The contracts -/

/-- A state satisfying the modes' precondition: the subkeys at `0x1000`,
the IV at `0x3000`, no data at `0x4000`, and the stack below `0x8000`. -/
def modeSat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x3000 | .a2 => 0x4000 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 104⟩]
  wr := [⟨0x3000, 8⟩, ⟨0x4000, 0⟩]

theorem modePub_iff (s₁ s₂ : State) : modePub s₁ s₂ ↔
    s₁.sp = s₂.sp ∧ s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
      s₁.gpr .a3 = s₂.gpr .a3 := by
  simp [modePub]

theorem cbcEncryptChained_verified :
    Verified RISCV64.target cbcEncryptChained
      (Spec.Idea.cbcEncryptChainedContract RISCV64.abi frameBytes) := by
  refine Verified.of_correct cbcEncryptChained_correct (cbcEncryptChained_constantTime _) ?_
  contract_implies [Spec.Idea.cbcEncryptChainedContract, Spec.Idea.cbcChainedSig,
    RISCV64.abi, RISCV64.argRegs, modeContract, cbcEncPost, modePub_iff] [modeSat] using modeSat

theorem cbcDecryptChained_verified :
    Verified RISCV64.target cbcDecryptChained
      (Spec.Idea.cbcDecryptChainedContract RISCV64.abi frameBytes) := by
  refine Verified.of_correct cbcDecryptChained_correct (cbcDecryptChained_constantTime _) ?_
  contract_implies [Spec.Idea.cbcDecryptChainedContract, Spec.Idea.cbcChainedSig,
    RISCV64.abi, RISCV64.argRegs, modeContract, cbcDecPost, modePub_iff] [modeSat] using modeSat

theorem ofb_verified : Verified RISCV64.target ofb (Spec.Idea.ofbContract RISCV64.abi frameBytes) := by
  refine Verified.of_correct ofb_correct (ofb_constantTime _) ?_
  contract_implies [Spec.Idea.ofbContract, Spec.Idea.ofbSig, RISCV64.abi, RISCV64.argRegs,
    modeContract, ofbPost, modePub_iff] [modeSat] using modeSat

theorem cfbEncrypt_verified :
    Verified RISCV64.target cfbEncrypt (Spec.Idea.cfbEncryptContract RISCV64.abi frameBytes) := by
  refine Verified.of_correct cfbEncrypt_correct (cfbEncrypt_constantTime _) ?_
  contract_implies [Spec.Idea.cfbEncryptContract, Spec.Idea.cfbSig, RISCV64.abi,
    RISCV64.argRegs, modeContract, cfbEncPost, modePub_iff] [modeSat] using modeSat

theorem cfbDecrypt_verified :
    Verified RISCV64.target cfbDecrypt (Spec.Idea.cfbDecryptContract RISCV64.abi frameBytes) := by
  refine Verified.of_correct cfbDecrypt_correct (cfbDecrypt_constantTime _) ?_
  contract_implies [Spec.Idea.cfbDecryptContract, Spec.Idea.cfbSig, RISCV64.abi,
    RISCV64.argRegs, modeContract, cfbDecPost, modePub_iff] [modeSat] using modeSat

end VG.Proof.Idea.RISCV64.Modes

end

end

/-!
# IDEA-CFB64 and IDEA-OFB of a message's last piece on RISC-V meet their contracts

The modes' CFB and OFB over a message's last piece (`Proof.Modes.RISCV64.cfbEncFinal_wp`,
`cfbDecFinal_wp`, `ofbFinal_wp`) over IDEA's core (`Mode.coreSpec`) meet the contracts,
with `stack := 80`, the frame of the whole-block functions (`ModesVerified.lean`),
whose precondition, with the data `len` bytes, is `seq`'s for the data a byte
at a time (`byteMode`). Constant time as the whole-block functions.
-/

@[expose] public section

namespace VG.Proof.Idea.RISCV64.Modes

open VG VG.RISCV64 VG.Impl.Idea.RISCV64 VG.Impl.Modes
open VG.Proof.Modes.RISCV64 (SeqPre ivR scrRegion Fb byteMode)
open VG.Proof.Idea.RISCV64.Mode (coreSpec KeyArgs layout)
open VG.Proof.Idea.RISCV64 (modePub modes_ofRegs)

/-- The final functions' postconditions. -/
def encFinalPost (s s' : State) : Prop :=
  Spec.Cfb.EncryptFinal (ciph s) 8 s.mem s'.mem (s.gpr .a1) (s.gpr .a2) (s.gpr .a3).toNat
def decFinalPost (s s' : State) : Prop :=
  Spec.Cfb.DecryptFinal (ciph s) 8 s.mem s'.mem (s.gpr .a1) (s.gpr .a2) (s.gpr .a3).toNat
def ofbFinalPost (s s' : State) : Prop :=
  Spec.Ofb.CryptFinal (ciph s) 8 s.mem s'.mem (s.gpr .a1) (s.gpr .a2) (s.gpr .a3).toNat

/-- A final function on RISC-V, with its frame below the stack pointer, the
data `len` bytes, and the postcondition `post`. -/
def finalContract (post : State → State → Prop) : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .a0, 104⟩
    let iv : Region := ⟨s.gpr .a1, 8⟩
    let data : Region := ⟨s.gpr .a2, (s.gpr .a3).toNat⟩
    let stack : Region := ⟨s.sp - frameBytes, frameBytes⟩
    s.rd = [key] ∧ s.wr = [iv, data] ∧
      key.Disjoint iv ∧ key.Disjoint data ∧ iv.Disjoint data ∧
      (s.gpr .a1).toNat + 8 ≤ 2 ^ 64 ∧ (s.gpr .a2).toNat + (s.gpr .a3).toNat ≤ 2 ^ 64 ∧
      s.sp.toNat % 16 = 0 ∧ frameBytes ≤ s.sp.toNat ∧ stack.Disjoint key ∧ stack.Disjoint iv ∧
      stack.Disjoint data
  post := post
  pub := modePub

theorem seqPreF_of {post : State → State → Prop} {s : State} (h : (finalContract post).pre s) :
    SeqPre core byteMode s := by
  obtain ⟨-, hwr, -, -, dVD, fV, fD, al, sp, -, dSV, dSD⟩ := h
  have e8 : 4 * core.bw = 8 := rfl
  have eS : scrRegion core (Fb s core) = ⟨s.sp - frameBytes, frameBytes⟩ := rfl
  have eV : ivR s core = ⟨s.gpr .a1, 8⟩ := rfl
  have eD : Proof.Modes.RISCV64.dataRegion (s.gpr .a2) byteMode.step (s.gpr .a3).toNat =
      ⟨s.gpr .a2, (s.gpr .a3).toNat⟩ := by
    simp only [Proof.Modes.RISCV64.dataRegion, byteMode, Nat.one_mul]
  refine ⟨al, sp, by rw [eV, hwr]; simp, fun _ => by rw [eV, hwr]; simp, by rw [e8]; exact fV,
    by rw [eD, hwr]; simp, by simp only [byteMode, Nat.one_mul]; exact fD, by rw [eD, eS]; exact dSD.symm,
    by rw [eV, eS]; exact dSV.symm, fun _ => by rw [eV, eD]; exact dVD, ⟨by decide, by rw [e8]; decide⟩, layout⟩

theorem keyArgsF_of {post : State → State → Prop} {s : State} (h : (finalContract post).pre s) :
    KeyArgs s (Proof.Modes.RISCV64.wrs0 core byteMode s) (Spec.Idea.scheduleAt s.mem (s.gpr .a0)) := by
  obtain ⟨hrd, -, -, dKD, -, -, -, -, -, dSK, -, -⟩ := h
  refine ⟨rfl, by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _), fun r hr => ?_⟩
  simp only [Proof.Modes.RISCV64.wrs0, Proof.Modes.RISCV64.wrs, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl
  · show (Region.mk (s.gpr .a0) 104).Disjoint ⟨s.gpr .a2, 1 * (s.gpr .a3).toNat⟩
    rw [Nat.one_mul]; exact dKD
  · exact dSK.symm

theorem cfbEncryptFinal_correct (s : State) (hs : (finalContract encFinalPost).pre s) :
    ∃ t s', Exec isa cfbEncryptFinal s t s' ∧ abiPreserved s s' ∧ (finalContract encFinalPost).post s s' :=
  WP.mono (Proof.Modes.RISCV64.cfbEncFinal_wp coreSpec (seqPreF_of hs) (keyArgsF_of hs))
    fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩

theorem cfbDecryptFinal_correct (s : State) (hs : (finalContract decFinalPost).pre s) :
    ∃ t s', Exec isa cfbDecryptFinal s t s' ∧ abiPreserved s s' ∧ (finalContract decFinalPost).post s s' :=
  WP.mono (Proof.Modes.RISCV64.cfbDecFinal_wp coreSpec (seqPreF_of hs) (keyArgsF_of hs))
    fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩

theorem ofbFinal_correct (s : State) (hs : (finalContract ofbFinalPost).pre s) :
    ∃ t s', Exec isa ofbFinal s t s' ∧ abiPreserved s s' ∧ (finalContract ofbFinalPost).post s s' :=
  WP.mono (Proof.Modes.RISCV64.ofbFinal_wp coreSpec (seqPreF_of hs) (keyArgsF_of hs))
    fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩

/-! ## Constant time -/

theorem cfbEncryptFinal_constantTime (pre : State → Prop) : ConstantTime isa pre modePub cfbEncryptFinal :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ hp => modes_ofRegs _ _ hp) (by taint_decide)

theorem cfbDecryptFinal_constantTime (pre : State → Prop) : ConstantTime isa pre modePub cfbDecryptFinal :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ hp => modes_ofRegs _ _ hp) (by taint_decide)

theorem ofbFinal_constantTime (pre : State → Prop) : ConstantTime isa pre modePub ofbFinal :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ hp => modes_ofRegs _ _ hp) (by taint_decide)

/-! ## The contracts -/

theorem cfbEncryptFinal_verified :
    Verified RISCV64.target cfbEncryptFinal (Spec.Idea.cfbEncryptFinalContract RISCV64.abi frameBytes) := by
  refine Verified.of_correct cfbEncryptFinal_correct (cfbEncryptFinal_constantTime _) ?_
  contract_implies [Spec.Idea.cfbEncryptFinalContract, Spec.Idea.cfbFinalSig, RISCV64.abi,
    RISCV64.argRegs, finalContract, encFinalPost, modePub_iff] [modeSat] using modeSat

theorem cfbDecryptFinal_verified :
    Verified RISCV64.target cfbDecryptFinal (Spec.Idea.cfbDecryptFinalContract RISCV64.abi frameBytes) := by
  refine Verified.of_correct cfbDecryptFinal_correct (cfbDecryptFinal_constantTime _) ?_
  contract_implies [Spec.Idea.cfbDecryptFinalContract, Spec.Idea.cfbFinalSig, RISCV64.abi,
    RISCV64.argRegs, finalContract, decFinalPost, modePub_iff] [modeSat] using modeSat

theorem ofbFinal_verified :
    Verified RISCV64.target ofbFinal (Spec.Idea.ofbFinalContract RISCV64.abi frameBytes) := by
  refine Verified.of_correct ofbFinal_correct (ofbFinal_constantTime _) ?_
  contract_implies [Spec.Idea.ofbFinalContract, Spec.Idea.ofbFinalSig, RISCV64.abi,
    RISCV64.argRegs, finalContract, ofbFinalPost, modePub_iff] [modeSat] using modeSat

end VG.Proof.Idea.RISCV64.Modes

end

end

/-!
# Idea on RISC-V, without secret residue

Each function, followed by `Impl.Scrub.RISCV64.scrubTail`
(`Impl.Idea.RISCV64.Fn`, the functions as emitted), which clears the
caller-saved registers and the stack its frames used. Their postconditions read the memory on return only
within their buffers (`RISCV64.Scrub.PostOut`), as on x86-64
(`Proof/Idea/X86_64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.Idea.RISCV64.Scrub

open VG.Spec.Idea VG.RISCV64 VG.RISCV64.Scrub VG.Proof.Idea.ScrubLocal

/-! ## Postconditions -/
theorem len_le (ln : BitVec 64) (k : Nat) :
    ((ArgWord.int abi.ptrBits).ofRaw ln).toNat * k ≤ ln.toNat * k :=
  Nat.le_refl _

theorem len_le1 (ln : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw ln).toNat ≤ ln.toNat * Elem.u8.size :=
  Nat.le_of_eq (Nat.mul_one _).symm

theorem expandKeyOut (stack : Nat) : PostOut (expandKeyContract RISCV64.abi stack) (expandKeySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 1) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [expandKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show scheduleAt m₂ sc = _
    rw [scheduleAt_of hb.2]
    exact h

theorem invertKeyOut (stack : Nat) : PostOut (invertKeyContract RISCV64.abi stack) (invertKeySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 1) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨inv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [invertKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show scheduleAt m₂ inv = _
    rw [scheduleAt_of hb.2]
    exact h

theorem ecbOut (stack : Nat) : PostOut (ecbContract RISCV64.abi stack) (ecbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [ecbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show blocksAt m₂ dt _ = _
    rw [blocksAt_of hb.2 (len_le ln 8)]
    exact h

theorem cbcEncryptOut (stack : Nat) : PostOut (cbcEncryptChainedContract RISCV64.abi stack) (cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cbcDecryptOut (stack : Nat) : PostOut (cbcDecryptChainedContract RISCV64.abi stack) (cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cfbEncryptOut (stack : Nat) : PostOut (cfbEncryptContract RISCV64.abi stack) (cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cfbDecryptOut (stack : Nat) : PostOut (cfbDecryptContract RISCV64.abi stack) (cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem ofbOut (stack : Nat) : PostOut (ofbContract RISCV64.abi stack) (ofbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [ofbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cfbEncryptFinalOut (stack : Nat) : PostOut (cfbEncryptFinalContract RISCV64.abi stack) (cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [bytesAt_of hb.2.2 (len_le1 ln), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cfbDecryptFinalOut (stack : Nat) : PostOut (cfbDecryptFinalContract RISCV64.abi stack) (cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [bytesAt_of hb.2.2 (len_le1 ln), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem ofbFinalOut (stack : Nat) : PostOut (ofbFinalContract RISCV64.abi stack) (ofbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [ofbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [bytesAt_of hb.2.2 (len_le1 ln), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

/-! ## The functions as emitted

Each theorem states that a function as emitted (`Impl.Idea.RISCV64.Fn`) meets its
contract in constant time and returns without secret residue
(`VerifiedScrubbed`, by `RISCV64.Scrub.verifiedScrubbedAll`, or
`verifiedScrubbedSel` for the selective cleanup, whose residue analysis the
kernel evaluates here): what its registration binds. -/

/-- `Spec.Idea.expandKeyApi` as emitted (`Impl.Idea.RISCV64.Fn.expandKey`) meets its contract
in constant time and returns without secret residue. -/
theorem expandKey_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.expandKey
      (Spec.Idea.expandKeyContract RISCV64.abi) 0 :=
  verifiedScrubbedAll (api := Spec.Idea.expandKeyApi) (W := 0) (rb := 0)
    { code := Impl.Idea.RISCV64.expandKey
      verified := Proof.Idea.RISCV64.expandKey_verified }
    (expandKeyOut _) (by dsimp only; lit_decide)

/-- `Spec.Idea.invertKeyApi` as emitted (`Impl.Idea.RISCV64.Fn.invertKey`) meets its contract
in constant time and returns without secret residue. -/
theorem invertKey_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.invertKey
      (Spec.Idea.invertKeyContract RISCV64.abi 16) 0 :=
  framedScrubbedAll (api := Spec.Idea.invertKeyApi) (W := 0) (rb := 0)
    { code := Impl.Idea.RISCV64.invertKey
      verified := Proof.Idea.RISCV64.invertKey_verified }
    (invertKeyOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.ecbApi` as emitted (`Impl.Idea.RISCV64.Fn.ecb`) meets its contract
in constant time and returns without secret residue. -/
theorem ecb_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.ecb
      (Spec.Idea.ecbContract RISCV64.abi 16) 0 :=
  framedScrubbedAll (api := Spec.Idea.ecbApi) (W := 0) (rb := 0)
    { code := Impl.Idea.RISCV64.ecb
      verified := Proof.Idea.RISCV64.ecb_verified }
    (ecbOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.cbcEncryptChainedApi` as emitted (`Impl.Idea.RISCV64.Fn.cbcEncryptChained`) meets its contract
in constant time and returns without secret residue. -/
theorem cbcEncryptChained_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.cbcEncryptChained
      (Spec.Idea.cbcEncryptChainedContract RISCV64.abi (Proof.Idea.RISCV64.Modes.frameBytes + 16)) 0 :=
  framedScrubbedAll (api := Spec.Idea.cbcEncryptChainedApi) (W := 80) (rb := 0)
    { code := Impl.Idea.RISCV64.cbcEncryptChained
      verified := Proof.Idea.RISCV64.Modes.cbcEncryptChained_verified }
    (cbcEncryptOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.cbcDecryptChainedApi` as emitted (`Impl.Idea.RISCV64.Fn.cbcDecryptChained`) meets its contract
in constant time and returns without secret residue. -/
theorem cbcDecryptChained_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.cbcDecryptChained
      (Spec.Idea.cbcDecryptChainedContract RISCV64.abi (Proof.Idea.RISCV64.Modes.frameBytes + 16)) 0 :=
  framedScrubbedAll (api := Spec.Idea.cbcDecryptChainedApi) (W := 80) (rb := 0)
    { code := Impl.Idea.RISCV64.cbcDecryptChained
      verified := Proof.Idea.RISCV64.Modes.cbcDecryptChained_verified }
    (cbcDecryptOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.cfbEncryptApi` as emitted (`Impl.Idea.RISCV64.Fn.cfbEncrypt`) meets its contract
in constant time and returns without secret residue. -/
theorem cfbEncrypt_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.cfbEncrypt
      (Spec.Idea.cfbEncryptContract RISCV64.abi (Proof.Idea.RISCV64.Modes.frameBytes + 16)) 0 :=
  framedScrubbedAll (api := Spec.Idea.cfbEncryptApi) (W := 80) (rb := 0)
    { code := Impl.Idea.RISCV64.cfbEncrypt
      verified := Proof.Idea.RISCV64.Modes.cfbEncrypt_verified }
    (cfbEncryptOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.cfbDecryptApi` as emitted (`Impl.Idea.RISCV64.Fn.cfbDecrypt`) meets its contract
in constant time and returns without secret residue. -/
theorem cfbDecrypt_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.cfbDecrypt
      (Spec.Idea.cfbDecryptContract RISCV64.abi (Proof.Idea.RISCV64.Modes.frameBytes + 16)) 0 :=
  framedScrubbedAll (api := Spec.Idea.cfbDecryptApi) (W := 80) (rb := 0)
    { code := Impl.Idea.RISCV64.cfbDecrypt
      verified := Proof.Idea.RISCV64.Modes.cfbDecrypt_verified }
    (cfbDecryptOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.cfbEncryptFinalApi` as emitted (`Impl.Idea.RISCV64.Fn.cfbEncryptFinal`) meets its contract
in constant time and returns without secret residue. -/
theorem cfbEncryptFinal_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.cfbEncryptFinal
      (Spec.Idea.cfbEncryptFinalContract RISCV64.abi (Proof.Idea.RISCV64.Modes.frameBytes + 16)) 0 :=
  framedScrubbedAll (api := Spec.Idea.cfbEncryptFinalApi) (W := 80) (rb := 0)
    { code := Impl.Idea.RISCV64.cfbEncryptFinal
      verified := Proof.Idea.RISCV64.Modes.cfbEncryptFinal_verified }
    (cfbEncryptFinalOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.cfbDecryptFinalApi` as emitted (`Impl.Idea.RISCV64.Fn.cfbDecryptFinal`) meets its contract
in constant time and returns without secret residue. -/
theorem cfbDecryptFinal_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.cfbDecryptFinal
      (Spec.Idea.cfbDecryptFinalContract RISCV64.abi (Proof.Idea.RISCV64.Modes.frameBytes + 16)) 0 :=
  framedScrubbedAll (api := Spec.Idea.cfbDecryptFinalApi) (W := 80) (rb := 0)
    { code := Impl.Idea.RISCV64.cfbDecryptFinal
      verified := Proof.Idea.RISCV64.Modes.cfbDecryptFinal_verified }
    (cfbDecryptFinalOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.ofbApi` as emitted (`Impl.Idea.RISCV64.Fn.ofb`) meets its contract
in constant time and returns without secret residue. -/
theorem ofb_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.ofb
      (Spec.Idea.ofbContract RISCV64.abi (Proof.Idea.RISCV64.Modes.frameBytes + 16)) 0 :=
  framedScrubbedAll (api := Spec.Idea.ofbApi) (W := 80) (rb := 0)
    { code := Impl.Idea.RISCV64.ofb
      verified := Proof.Idea.RISCV64.Modes.ofb_verified }
    (ofbOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

/-- `Spec.Idea.ofbFinalApi` as emitted (`Impl.Idea.RISCV64.Fn.ofbFinal`) meets its contract
in constant time and returns without secret residue. -/
theorem ofbFinal_scrubbed :
    VerifiedScrubbed RISCV64.target Impl.Idea.RISCV64.Fn.ofbFinal
      (Spec.Idea.ofbFinalContract RISCV64.abi (Proof.Idea.RISCV64.Modes.frameBytes + 16)) 0 :=
  framedScrubbedAll (api := Spec.Idea.ofbFinalApi) (W := 80) (rb := 0)
    { code := Impl.Idea.RISCV64.ofbFinal
      verified := Proof.Idea.RISCV64.Modes.ofbFinal_verified }
    (ofbFinalOut _) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

end VG.Proof.Idea.RISCV64.Scrub
