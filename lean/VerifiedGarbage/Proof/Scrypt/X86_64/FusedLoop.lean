module

public import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Scrypt.Memory
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Scrypt.X86_64.Salsa
import VerifiedGarbage.Proof.MdStream.X86_64.Common
public import VerifiedGarbage.Impl.Scrypt.X86_64.BlockMixFused
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Scrypt.X86_64.Salsa
meta import VerifiedGarbage.Proof.Scrypt.Memory
meta import VerifiedGarbage.Proof.MdStream.X86_64.Common
meta import VerifiedGarbage.Impl.Scrypt.X86_64.BlockMixFused
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-! ### `Scrypt.X86_64.Retained`, which only this module used -/

section

/-! The scalar BlockMix state retained between Salsa invocations. -/

@[expose] public section

namespace VG.Proof.Scrypt.X86_64.Retained
open VG VG.X86_64 VG.Impl.Scrypt.X86_64
open VG.Spec.Scrypt (Word)

/-- The words outside the rounds: those with `inReg` in their registers, the
others (7 and 12–15) in their slots. -/
structure Words (p : Addr) (v : Vector Word 16) (s : State) : Prop where
  regs : ∀ k (hk : inReg k), s.gpr (wreg k) = (v[k]'(by omega_using [hk.1])).setWidth 64
  slots : ∀ k (hk : k < 16), ¬ inReg k → s.mem.readW (bufAt p (slotOff k)) 32 = (v[k]'(by omega_using [hk]))
  rsi : s.gpr .rsi = p

/-- Word 7 to `rdi` for the rounds. -/
theorem Words.enter {p : Addr} {v : Vector Word 16} {s : State} (h : Words p v s)
    (hw : scR p ∈ s.wr) :
    WP isa (.block [.mov32 .rdi (.mem (at_ .rsi (slotOff 7)))]) s fun t => RI p v t t ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .rsp = s.gpr .rsp := by
  have hin : InRegions (s.rd ++ s.wr) (bufAt p (slotOff 7)) 4 := in_sc hw (by decide)
  have hr : readSrc32 s (.mem (at_ .rsi (slotOff 7))) = some (v[7]'(by decide)) := by
    simp only [readSrc32, ea_at, h.rsi, State.load32, hin, ite_true]
    rw [h.slots 7 (by decide) (by decide)]
  refine wp_cons (mov32_upd (d := .rdi) hr) fun t u => WP.block_nil ?_
  refine ⟨⟨fun k hk => ?_, fun k hk h12 => ?_, Frame.refl _ _, rfl, rfl,
    (u.other _ (by decide)).trans h.rsi, rfl⟩, u.mem, u.rd, u.wr, u.other _ (by decide)⟩
  · by_cases e : k = 7
    · subst k; exact u.gpr
    · rw [u.other _ (wreg_ne k ⟨hk, e⟩).2.2.1]; exact h.regs k ⟨hk, e⟩
  · rw [u.mem]; exact h.slots k hk (by omega_using [h12])

/-- Word 7 back to its slot after the rounds, and `rdi` back from `xmm0`. -/
theorem Words.exit {p d : Addr} {v : Vector Word 16} {s₀ s : State} (h : RI p v s₀ s)
    (hw : scR p ∈ s.wr) (hx : s.xmm .xmm0 = (0 : BitVec 64) ++ d) :
    WP isa (.block [.store32 (at_ .rsi (slotOff 7)) .rdi, .movqR .rdi .xmm0]) s fun t =>
      Words p v t ∧ t.gpr .rdi = d ∧ Frame [slotR p] s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rsp = s.gpr .rsp := by
  have hout : InRegions s.wr (s.ea (at_ .rsi (slotOff 7))) 4 := by
    rw [ea_at, h.rsi]; exact out_sc hw (by decide)
  refine WP.block_cons_iff.mpr ⟨_, store32_exec hout, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩⟩
  rw [ea_at, h.rsi]
  have m7 : ∀ k (hk : k < 16), 12 ≤ k → (s.mem.writeW (bufAt p (slotOff 7)) ((s.gpr .rdi).setWidth 32)).readW
      (bufAt p (slotOff k)) 32 = s.mem.readW (bufAt p (slotOff k)) 32 := fun k hk h12 =>
    readW_writeW_off _ _ _ (by omega_using []) (by simp only [slotOff]; omega_using [hk]) (by decide)
      (by simp only [slotOff]; omega_using [hk, h12])
  refine ⟨⟨fun k hk => ?_, fun k hk h12 => ?_, ?_⟩, ?_, ?_, rfl, rfl, ?_⟩
  · rw [RegUpd.gpr_setReg_of_ne _ _ (wreg_ne k hk).2.2.1]; exact h.regs k hk.1
  · show (s.mem.writeW _ _).readW _ _ = _
    by_cases e : k = 7
    · subst k
      rw [Mem.readW_writeW_self32, show Reg.rdi = wreg 7 from rfl, h.regs 7 (by decide)]
      simp
    · rw [m7 k hk (by omega_using [h12, e])]; exact h.slots k hk (by omega_using [h12, e])
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide : ¬Reg.rsi = .rdi)]; exact h.rsi
  · rw [RegUpd.gpr_setReg_self]
    show (s.xmm .xmm0).extractLsb' 0 64 = d
    rw [hx, BitVec.extractLsb'_append_eq_right]
  · exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (contains_off (by decide) (by decide))
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide : ¬Reg.rsp = .rdi), h.rsp]

theorem Words.reg {p : Addr} {v : Vector Word 16} {s t : State} (h : Words p v s)
    {k : Nat} (hk : inReg k) {x : Word} (u : Upd (wreg k) (x.setWidth 64) s t) :
    Words p (v.set k x) t := by
  refine ⟨fun j hj => ?_, fun j hj h12 => ?_, (u.other _ (wreg_ne k hk).2.1.symm).trans h.rsi⟩
  · simp only [Vector.getElem_set]
    by_cases e : k = j
    · subst j; simp only [ite_true, u.gpr]
    · rw [ite_eq_right e, u.other _ (fun e' => e (wreg_inj k hk.1 j hj.1 e'.symm)), h.regs j hj]
  · rw [Vector.getElem_set, ite_eq_right (by omega_using [hk, h12]), u.mem]; exact h.slots j hj h12

theorem nr {k : Nat} (h : ¬ inReg k) : k = 7 ∨ 12 ≤ k := by
  simp only [inReg] at h; omega

theorem slot_apart (j : Nat) (hj : j < 16) (k : Nat) (hk : k < 16) (h₁ : ¬ inReg j) (h₂ : ¬ inReg k)
    (e : j ≠ k) : slotOff j + 4 ≤ slotOff k ∨ slotOff k + 4 ≤ slotOff j := by
  simp only [slotOff]; rcases nr h₁ with rfl | h₁ <;> rcases nr h₂ with rfl | h₂ <;> omega

theorem Words.store {p a : Addr} {v : Vector Word 16} {s : State} (h : Words p v s)
    {x : Word} (hd : (slotR p).Disjoint ⟨a, 4⟩) :
    Words p v {s with mem := s.mem.writeW a x} := by
  refine ⟨h.regs, fun k hk h12 => ?_, h.rsi⟩
  rw [Mem.readW_writeW_sep (hd.sep (contains_off (by simp only [slotOff]; omega_using [hk, nr h12])
    (by simp only [slotOff]; omega_using [hk, nr h12])) (Region.contains_self _ _)) (by decide)]
  exact h.slots k hk h12

theorem xor_reg {p : Addr} {v : Vector Word 16} {s : State} (h : Words p v s)
    {k : Nat} (hk : inReg k) {x : Word}
    (hr : readSrc32 s (.mem (at_ .rax (4 * k))) = some x)
    (hw : InRegions s.wr (s.ea (at_ .rdi (4 * k))) 4)
    (hd : (slotR p).Disjoint ⟨s.ea (at_ .rdi (4 * k)), 4⟩) :
    WP isa (.block (fusedXorWord k)) s fun t =>
      Words p (v.set k ((v[k]'(by omega_using [hk.1])) ^^^ x)) t ∧
      t.mem = s.mem.writeW (s.ea (at_ .rdi (4 * k))) ((v[k]'(by omega_using [hk.1])) ^^^ x) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ r, r ≠ wreg k → t.gpr r = s.gpr r) := by
  rw [fusedXorWord, ite_eq_left hk]
  refine wp_cons (xor32_upd (d := wreg k) hr) fun t u => ?_
  have val : t.gpr (wreg k) = ((v[k]'(by omega_using [hk.1])) ^^^ x).setWidth 64 := by
    rw [u.gpr, h.regs k hk]; simp
  have hu : Upd (wreg k) (((v[k]'(by omega_using [hk.1])) ^^^ x).setWidth 64) s t := {u with gpr := val}
  have ea : t.ea (at_ .rdi (4 * k)) = s.ea (at_ .rdi (4 * k)) := by
    rw [ea_at, ea_at, u.other _ (wreg_ne k hk).2.2.1.symm]
  refine WP.block_cons_iff.mpr ⟨_, store32_exec (by rw [ea, u.wr]; exact hw), WP.block_nil ?_⟩
  have val32 : (t.gpr (wreg k)).setWidth 32 = (v[k]'(by omega_using [hk.1])) ^^^ x := by rw [val]; simp
  rw [ea, val32]
  exact ⟨(h.reg hk hu).store hd, by rw [u.mem], u.rd, u.wr, u.other⟩
theorem finish_reg {p : Addr} {v : Vector Word 16} {s : State} (h : Words p v s)
    {k : Nat} (hk : inReg k) {x : Word}
    (hr : readSrc32 s (.mem (at_ .rdi (4 * k))) = some x)
    (hw : InRegions s.wr (s.ea (at_ .rdi (4 * k))) 4)
    (hd : (slotR p).Disjoint ⟨s.ea (at_ .rdi (4 * k)), 4⟩) :
    WP isa (.block (fusedFinishWord k)) s fun t =>
      Words p (v.set k ((v[k]'(by omega_using [hk.1])) + x)) t ∧
      t.mem = s.mem.writeW (s.ea (at_ .rdi (4 * k))) ((v[k]'(by omega_using [hk.1])) + x) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ r, r ≠ wreg k → t.gpr r = s.gpr r) := by
  rw [fusedFinishWord, finishWord, ite_eq_left hk, ite_eq_left hk, List.append_nil]
  refine wp_cons (add32_upd (d := wreg k) hr) fun t u => ?_
  have val : t.gpr (wreg k) = ((v[k]'(by omega_using [hk.1])) + x).setWidth 64 := by
    rw [u.gpr, h.regs k hk]; simp
  have hu : Upd (wreg k) (((v[k]'(by omega_using [hk.1])) + x).setWidth 64) s t := {u with gpr := val}
  have ea : t.ea (at_ .rdi (4 * k)) = s.ea (at_ .rdi (4 * k)) := by
    rw [ea_at, ea_at, u.other _ (wreg_ne k hk).2.2.1.symm]
  refine WP.block_cons_iff.mpr ⟨_, store32_exec (by rw [ea, u.wr]; exact hw), WP.block_nil ?_⟩
  have val32 : (t.gpr (wreg k)).setWidth 32 = (v[k]'(by omega_using [hk.1])) + x := by rw [val]; simp
  rw [ea, val32]
  exact ⟨(h.reg hk hu).store hd, by rw [u.mem], u.rd, u.wr, u.other⟩


theorem Words.rax {p : Addr} {v : Vector Word 16} {s t : State} (h : Words p v s)
    {x : BitVec 64} (u : Upd .rax x s t) : Words p v t :=
  ⟨fun k hk => (u.other _ (wreg_ne k hk).1).trans (h.regs k hk),
    fun k hk h12 => u.mem ▸ h.slots k hk h12, (u.other _ (by decide)).trans h.rsi⟩

theorem Words.slot {p : Addr} {v : Vector Word 16} {s : State} (h : Words p v s)
    {k : Nat} (hk : k < 16) (h12 : ¬ inReg k) (x : Word) :
    Words p (v.set k x) {s with mem := s.mem.writeW (bufAt p (slotOff k)) x} := by
  refine ⟨fun j hj => ?_, fun j hj hj12 => ?_, h.rsi⟩
  · rw [Vector.getElem_set, ite_eq_right (by omega_using [h12, hj])]; exact h.regs j hj
  · by_cases e : k = j
    · subst j; rw [Vector.getElem_set, ite_eq_left rfl]; exact Mem.readW_writeW_self32 _ _ _
    · rw [Vector.getElem_set, ite_eq_right e]
      rw [readW_writeW_off _ _ _ (by omega_using []) (by simp only [slotOff]; omega_using [hj])
        (by simp only [slotOff]; omega_using [hk, nr h12]) (by omega_using [slot_apart k hk j hj h12 hj12 e])]
      exact h.slots j hj hj12

theorem finish_slot {p : Addr} {v : Vector Word 16} {s : State} (h : Words p v s)
    {k : Nat} (hk : k < 16) (h12 : ¬ inReg k) {x : Word}
    (hr : readSrc32 s (.mem (at_ .rdi (4 * k))) = some x)
    (hs : InRegions s.wr (bufAt p (slotOff k)) 4)
    (hw : InRegions s.wr (s.ea (at_ .rdi (4 * k))) 4)
    (hd : (slotR p).Disjoint ⟨s.ea (at_ .rdi (4 * k)), 4⟩) :
    WP isa (.block (fusedFinishWord k)) s fun t =>
      Words p (v.set k ((v[k]'(by omega_using [hk])) + x)) t ∧
      t.mem = (s.mem.writeW (s.ea (at_ .rdi (4 * k))) ((v[k]'(by omega_using [hk])) + x)).writeW
        (bufAt p (slotOff k)) ((v[k]'(by omega_using [hk])) + x) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ r, r ≠ .rax → t.gpr r = s.gpr r) := by
  rw [fusedFinishWord, finishWord, ite_eq_right h12, ite_eq_right h12]
  have read : readSrc32 s (.mem (at_ .rsi (slotOff k))) = some (v[k]'hk) := by
    simp only [readSrc32, ea_at, h.rsi, State.load32,
      VG.Proof.Scrypt.Memory.InRegions.right hs, ite_true, h.slots k hk h12]
  refine wp_cons (mov32_upd (d := .rax) read) fun a ua => ?_
  have hb : readSrc32 a (.mem (at_ .rdi (4 * k))) = some x := by
    have hin := VG.Proof.Scrypt.Memory.InRegions.right (rd := s.rd) hw
    have he : a.ea (at_ .rdi (4 * k)) = s.ea (at_ .rdi (4 * k)) := by
      rw [ea_at, ea_at, ua.other _ (by decide)]
    simp only [readSrc32, State.load32, he, ua.mem, ua.rd, ua.wr, hin, ite_true]
    simpa only [readSrc32, State.load32, hin, ite_true] using hr
  refine wp_cons (add32_upd (d := .rax) hb) fun b ub => ?_
  have hbwords := (h.rax ua).rax ub
  have val : (b.gpr .rax).setWidth 32 = (v[k]'hk) + x := by rw [ub.gpr, ua.gpr]; simp
  have ea : b.ea (at_ .rdi (4 * k)) = s.ea (at_ .rdi (4 * k)) := by
    rw [ea_at, ea_at, ub.other _ (by decide), ua.other _ (by decide)]
  have es : b.ea (at_ .rsi (slotOff k)) = bufAt p (slotOff k) := by rw [ea_at, hbwords.rsi]
  refine WP.block_cons_iff.mpr ⟨_, store32_exec (by rw [ea, ub.wr, ua.wr]; exact hw), ?_⟩
  change WP isa (.block [.store32 (at_ .rsi (slotOff k)) .rax])
    {b with mem := b.mem.writeW (b.ea (at_ .rdi (4 * k))) ((b.gpr .rax).setWidth 32)} _
  rw [ea, val]
  refine WP.block_cons_iff.mpr ⟨_, store32_exec (by change InRegions b.wr (b.ea (at_ .rsi (slotOff k))) 4; rw [es, ub.wr, ua.wr]; exact hs),
    WP.block_nil ?_⟩
  change Words p _ {b with mem := (b.mem.writeW _ _).writeW (b.ea (at_ .rsi (slotOff k))) ((b.gpr .rax).setWidth 32)} ∧ _
  rw [es, val]
  exact ⟨(hbwords.store hd).slot hk h12 _, by change (b.mem.writeW _ _).writeW (b.ea (at_ .rsi (slotOff k))) _ = _; rw [es, ub.mem, ua.mem], ub.rd.trans ua.rd,
    ub.wr.trans ua.wr, fun r hr => (ub.other r hr).trans (ua.other r hr)⟩

def finishMem (p d : Addr) (k : Nat) (x : Word) (m : Mem) : Mem :=
  let m := m.writeW (bufAt d (4 * k)) x
  if inReg k then m else m.writeW (bufAt p (slotOff k)) x

theorem finishMem_out {p d : Addr} (hd : (bR d).Disjoint (slotR p)) {k : Nat}
    (hk : k < 16) (x : Word) (m : Mem) (j : Nat) (hj : j < 16) :
    (finishMem p d k x m).readW (bufAt d (4 * j)) 32 =
      if k = j then x else m.readW (bufAt d (4 * j)) 32 := by
  have e : (m.writeW (bufAt d (4 * k)) x).readW (bufAt d (4 * j)) 32 =
      if k = j then x else m.readW (bufAt d (4 * j)) 32 := by
    by_cases eq : k = j
    · subst j; rw [ite_eq_left rfl, Mem.readW_writeW_self32]
    · rw [ite_eq_right eq, readW_writeW_off _ _ _ (by omega_using []) (by omega_using [hj]) (by omega_using [hk]) (by omega_using [eq])]
  unfold finishMem
  split
  · exact e
  · rename_i h12
    rw [Mem.readW_writeW_sep (hd.sep (contains_off (by omega_using [hj]) (by omega_using [hj]))
      (contains_off (by simp only [slotOff]; omega_using [hk, nr h12]) (by simp only [slotOff]; omega_using [hk, nr h12]))) (by decide)]
    exact e

theorem finishMem_frame (p d : Addr) {k : Nat} (hk : k < 16) (x : Word) (m : Mem) :
    Frame [bR d, slotR p] m (finishMem p d k x m) := by
  have f : Frame [bR d, slotR p] m (m.writeW (bufAt d (4 * k)) x) :=
    (Frame.refl _ _).writeW (r := bR d) (by simp) _ (contains_off (by omega_using [hk]) (by omega_using [hk]))
  unfold finishMem
  split
  · exact f
  · rename_i hn
    exact f.writeW (r := slotR p) (by simp) _ (contains_off (by simp only [slotOff]; omega_using [hk, nr hn])
      (by simp only [slotOff]; omega_using [hk, nr hn]))

theorem finish_word {p d : Addr} {v : Vector Word 16} {s : State} (h : Words p v s)
    (hdi : s.gpr .rdi = d) {k : Nat} (hk : k < 16) {x : Word}
    (hr : readSrc32 s (.mem (at_ .rdi (4 * k))) = some x)
    (hs : InRegions s.wr (bufAt p (slotOff k)) 4)
    (hw : InRegions s.wr (bufAt d (4 * k)) 4)
    (hd : (bR d).Disjoint (slotR p)) :
    WP isa (.block (fusedFinishWord k)) s fun t =>
      Words p (v.set k ((v[k]'hk) + x)) t ∧
      t.mem = finishMem p d k ((v[k]'hk) + x) s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .rdi = d ∧ t.gpr .rsp = s.gpr .rsp := by
  have ea : s.ea (at_ .rdi (4 * k)) = bufAt d (4 * k) := by rw [ea_at, hdi]
  have sep : (slotR p).Disjoint ⟨s.ea (at_ .rdi (4 * k)), 4⟩ := by
    rw [ea]; exact hd.symm.sub_right (by simpa only [bufAt, ofInt_natCast] using
      (Offset.sub_base d (d := 4 * k) (n := 4) (k := 64) (by omega_using [hk])))
  by_cases h12 : inReg k
  · exact WP.mono (finish_reg h h12 hr (ea ▸ hw) sep) fun t ⟨ht, mt, rd, wr, gr⟩ =>
      ⟨ht, by rw [finishMem, ite_eq_left h12, mt, ea], rd, wr,
        (gr _ (wreg_ne k h12).2.2.1.symm).trans hdi, gr _ (wreg_ne k h12).2.2.2.symm⟩
  · exact WP.mono (finish_slot h hk h12 hr hs (ea ▸ hw) sep) fun t ⟨ht, mt, rd, wr, gr⟩ =>
      ⟨ht, by rw [finishMem, ite_eq_right h12, mt, ea], rd, wr,
        (gr _ (by decide)).trans hdi, gr _ (by decide)⟩

def sumPrefix (v x : Vector Word 16) (n : Nat) : Vector Word 16 :=
  Vector.ofFn fun j => if j.1 < n then v[j] + x[j] else v[j]

theorem sumPrefix_set (v x : Vector Word 16) {n : Nat} (hn : n < 16) :
    (sumPrefix v x n).set n (v[n] + x[n]) = sumPrefix v x (n + 1) := by
  apply Vector.ext
  intro j hj
  simp only [sumPrefix, Vector.getElem_set, Vector.getElem_ofFn]
  by_cases e : n = j
  · subst j; simp
  · rw [ite_eq_right e]
    by_cases h : j < n
    · rw [ite_eq_left h, ite_eq_left (by omega_using [h])]
    · rw [ite_eq_right h, ite_eq_right (by omega_using [e, h])]

structure FinishInv (p d : Addr) (v x : Vector Word 16) (s₀ : State) (n : Nat) (s : State) : Prop where
  words : Words p (sumPrefix v x n) s
  out : ∀ j (hj : j < 16), s.mem.readW (bufAt d (4 * j)) 32 =
    if j < n then v[j] + x[j] else x[j]
  frame : Frame [bR d, slotR p] s₀.mem s.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  rdi : s.gpr .rdi = d
  rsp : s.gpr .rsp = s₀.gpr .rsp

theorem finish_step {p d : Addr} {v x : Vector Word 16} {s₀ s : State} {n : Nat}
    (hn : n < 16) (h : FinishInv p d v x s₀ n s)
    (hs : scR p ∈ s₀.wr) (hb : bR d ∈ s₀.wr) (hd : (bR d).Disjoint (slotR p)) :
    WP isa (.block (fusedFinishWord n)) s (FinishInv p d v x s₀ (n + 1)) := by
  have hw : InRegions s.wr (bufAt d (4 * n)) 4 := by rw [h.wr]; exact out_b hb (by omega_using [hn])
  have hr : readSrc32 s (.mem (at_ .rdi (4 * n))) = some x[n] := by
    have hi : InRegions (s.rd ++ s.wr) (s.ea (at_ .rdi (4 * n))) 4 := by
      rw [ea_at, h.rdi]; exact VG.Proof.Scrypt.Memory.InRegions.right hw
    rw [ea_at, h.rdi] at hi
    simp only [readSrc32, State.load32, ea_at, h.rdi, hi, ite_true, h.out n hn,
      ite_eq_right (Nat.lt_irrefl n)]
  have val : (sumPrefix v x n)[n] = v[n] := by simp [sumPrefix]
  refine WP.mono (finish_word h.words h.rdi hn hr
    (by rw [h.wr]; exact out_sc hs (by simp only [slotOff]; omega_using [hn])) hw hd) fun t ⟨ht, mt, rd, wr, di, sp⟩ => ?_
  rw [val] at ht mt
  rw [sumPrefix_set v x hn] at ht
  refine ⟨ht, fun j hj => ?_, ?_, rd.trans h.rd, wr.trans h.wr, di, sp.trans h.rsp⟩
  · rw [mt, finishMem_out hd hn _ _ j hj, h.out j hj]
    by_cases e : n = j
    · subst j; simp
    · rw [ite_eq_right e]
      by_cases hjn : j < n
      · rw [ite_eq_left hjn, ite_eq_left (by omega_using [hjn])]
      · rw [ite_eq_right hjn, ite_eq_right (by omega_using [e, hjn])]
  · rw [mt]; exact h.frame.trans (finishMem_frame p d hn _ _)


theorem finish_ok {p d : Addr} {v x : Vector Word 16} {s : State} (h : Words p v s)
    (ho : ∀ j (hj : j < 16), s.mem.readW (bufAt d (4 * j)) 32 = x[j])
    (hs : scR p ∈ s.wr) (hb : bR d ∈ s.wr) (hd : (bR d).Disjoint (slotR p))
    (hdi : s.gpr .rdi = d) :
    WP isa (.block ((List.range 16).flatMap fusedFinishWord)) s fun t =>
      Words p (v.zipWith (· + ·) x) t ∧
      (∀ j (hj : j < 16), t.mem.readW (bufAt d (4 * j)) 32 = v[j] + x[j]) ∧
      Frame [bR d, slotR p] s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rdi = d ∧ t.gpr .rsp = s.gpr .rsp := by
  have hzero : sumPrefix v x 0 = v := by ext j hj; simp [sumPrefix]
  have hfull : sumPrefix v x 16 = v.zipWith (· + ·) x := by
    apply Vector.ext
    intro j hj
    simp only [sumPrefix, Vector.getElem_ofFn, Vector.getElem_zipWith, ite_eq_left hj]
    rfl
  have ini : FinishInv p d v x s 0 s :=
    ⟨by rw [hzero]; exact h, fun j hj => by simpa using ho j hj, Frame.refl _ _, rfl, rfl, hdi, rfl⟩
  refine WP.mono (wp_range_flatMap (M := isa) (f := fusedFinishWord) (N := 16) (FinishInv p d v x s)
    (fun k t hk ht => finish_step hk ht hs hb hd) 16 (Nat.le_refl _) s ini) fun t ht => ?_
  exact ⟨by rw [← hfull]; exact ht.words, fun j hj => by simpa only [ite_eq_left hj] using ht.out j hj,
    ht.frame, ht.rd, ht.wr, ht.rdi, ht.rsp⟩


def xorPrefix (v x : Vector Word 16) (n : Nat) : Vector Word 16 :=
  Vector.ofFn fun j => if j.1 < n ∧ inReg j.1 then v[j] ^^^ x[j] else v[j]

theorem xorPrefix_set (v x : Vector Word 16) {n : Nat} (hn : inReg n) :
    (xorPrefix v x n).set n (v[n]'(by omega_using [hn.1]) ^^^ x[n]'(by omega_using [hn.1])) =
      xorPrefix v x (n + 1) := by
  apply Vector.ext
  intro j hj
  simp only [xorPrefix, Vector.getElem_set, Vector.getElem_ofFn]
  by_cases e : n = j
  · subst j; simp [hn]
  · rw [ite_eq_right e]
    by_cases h : j < n ∧ inReg j
    · rw [ite_eq_left h, ite_eq_left (by omega_using [h])]
    · rw [ite_eq_right h, ite_eq_right (by omega_using [e, h])]

theorem xorPrefix_seven (v x : Vector Word 16) : xorPrefix v x 7 = xorPrefix v x 8 := by
  apply Vector.ext
  intro j hj
  simp only [xorPrefix, Vector.getElem_ofFn]
  by_cases h : j < 7 ∧ inReg j
  · rw [ite_eq_left h, ite_eq_left (by omega_using [h])]
  · rw [ite_eq_right h, ite_eq_right (by omega_using [h])]

structure XorRegsInv (p d src : Addr) (v x : Vector Word 16) (s₀ : State) (n : Nat) (s : State) : Prop where
  words : Words p (xorPrefix v x n) s
  out : ∀ j (hj : j < 16), j < n → inReg j → s.mem.readW (bufAt d (4 * j)) 32 = v[j] ^^^ x[j]
  bound : n ≤ 16
  frame : Frame [bR d] s₀.mem s.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  rdi : s.gpr .rdi = d
  rax : s.gpr .rax = src
  rsp : s.gpr .rsp = s₀.gpr .rsp

theorem xor_regs_step {p d src : Addr} {v x : Vector Word 16} {s₀ s : State} {n : Nat}
    (hn12 : n < 12) (h : XorRegsInv p d src v x s₀ n s)
    (hx : ∀ j (hj : j < 16), s₀.mem.readW (bufAt src (4 * j)) 32 = x[j])
    (hi : bR src ∈ s₀.rd ++ s₀.wr) (hb : bR d ∈ s₀.wr)
    (hd : (bR d).Disjoint (slotR p)) (hsrc : (bR src).Disjoint (bR d)) :
    WP isa (.block (fusedXorWord n)) s (XorRegsInv p d src v x s₀ (n + 1)) := by
  by_cases e7 : n = 7
  · subst n
    rw [fusedXorWord, ite_eq_right (by decide)]
    refine WP.block_nil ⟨by rw [← xorPrefix_seven]; exact h.words, fun j hj hjn hr => h.out j hj
      (by omega_using [hjn, hr]) hr, by decide, h.frame, h.rd, h.wr, h.rdi, h.rax, h.rsp⟩
  have hn : inReg n := ⟨hn12, e7⟩
  have ea : s.ea (at_ .rdi (4 * n)) = bufAt d (4 * n) := by rw [ea_at, h.rdi]
  have hw : InRegions s.wr (s.ea (at_ .rdi (4 * n))) 4 := by
    rw [ea, h.wr]; exact out_b hb (by omega_using [hn12])
  have hr : readSrc32 s (.mem (at_ .rax (4 * n))) = some x[n] := by
    have hin : InRegions (s.rd ++ s.wr) (bufAt src (4 * n)) 4 := by
      rw [h.rd, h.wr]; exact ⟨_, hi, (contains_off (by omega_using [hn12]) (by omega_using [hn12]))⟩
    have mem := h.frame.readW (r := bR src) (a := bufAt src (4 * n)) (w := 32) (contains_off (by omega_using [hn12]) (by omega_using [hn12]))
      (fun R hR => by simp only [List.mem_singleton] at hR; subst R; exact hsrc) (by decide : 32 / 8 < 2 ^ 64)
    simp only [readSrc32, State.load32, ea_at, h.rax, hin, ite_true]
    rw [mem, hx n (by omega_using [hn12])]
  have sep : (slotR p).Disjoint ⟨s.ea (at_ .rdi (4 * n)), 4⟩ := by
    rw [ea]; exact hd.symm.sub_right (by simpa only [bufAt, ofInt_natCast] using
      (Offset.sub_base d (d := 4 * n) (n := 4) (k := 64) (by omega_using [hn12])))
  refine WP.mono (xor_reg h.words hn hr hw sep) fun t ⟨ht, mt, rd, wr, gr⟩ => ?_
  have val : (xorPrefix v x n)[n] = v[n] := by simp [xorPrefix]
  rw [val] at ht mt
  rw [xorPrefix_set v x hn] at ht
  rw [ea] at mt
  refine ⟨ht, fun j hj hjn hjr => ?_, by omega_using [hn12], ?_, rd.trans h.rd, wr.trans h.wr,
    (gr _ (wreg_ne n hn).2.2.1.symm).trans h.rdi,
    (gr _ (wreg_ne n hn).1.symm).trans h.rax, (gr _ (wreg_ne n hn).2.2.2.symm).trans h.rsp⟩
  · rw [mt]
    by_cases e : n = j
    · subst j; exact Mem.readW_writeW_self32 _ _ _
    · rw [readW_writeW_off _ _ _ (by omega_using []) (by omega_using [hj]) (by omega_using [hn12]) (by omega_using [e])]
      exact h.out j hj (by omega_using [hjn, e]) hjr
  · rw [mt]; exact h.frame.writeW (r := bR d) (by simp) _ (contains_off (by omega_using [hn12]) (by omega_using [hn12]))

theorem xor_slot {p d src : Addr} {s : State} {k : Nat} (hk : k < 16)
    (hsi : s.gpr .rsi = p) (hdi : s.gpr .rdi = d) (ha : s.gpr .rax = src)
    {v x : Word} (hv : s.mem.readW (bufAt p (slotOff k)) 32 = v)
    (hx : s.mem.readW (bufAt src (4 * k)) 32 = x)
    (hs : InRegions s.wr (bufAt p (slotOff k)) 4)
    (hi : InRegions (s.rd ++ s.wr) (bufAt src (4 * k)) 4)
    (ho : InRegions s.wr (bufAt d (4 * k)) 4) :
    WP isa (.block (fusedXorSlot k)) s fun t =>
      t.mem = (s.mem.writeW (bufAt d (4 * k)) (v ^^^ x)).writeW (bufAt p (slotOff k)) (v ^^^ x) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .rcx = (v ^^^ x).setWidth 64 ∧
      (∀ r, r ≠ .rcx → t.gpr r = s.gpr r) := by
  have _ := hk
  rw [fusedXorSlot]
  have read : readSrc32 s (.mem (at_ .rsi (slotOff k))) = some v := by
    simp only [readSrc32, ea_at, hsi, State.load32,
      VG.Proof.Scrypt.Memory.InRegions.right hs, ite_true, hv]
  refine wp_cons (mov32_upd (d := .rcx) read) fun a ua => ?_
  have hr : readSrc32 a (.mem (at_ .rax (4 * k))) = some x := by
    simp only [readSrc32, State.load32, ea_at, ua.other _ (by decide : Reg.rax ≠ .rcx),
      ha, ua.rd, ua.wr, ua.mem, hi, ite_true, hx]
  refine wp_cons (xor32_upd (d := .rcx) hr) fun b ub => ?_
  have val : b.gpr .rcx = (v ^^^ x).setWidth 64 := by rw [ub.gpr, ua.gpr]; simp
  have val32 : (b.gpr .rcx).setWidth 32 = v ^^^ x := by rw [val]; simp
  have ea : b.ea (at_ .rdi (4 * k)) = bufAt d (4 * k) := by
    rw [ea_at, ub.other _ (by decide), ua.other _ (by decide), hdi]
  have es : b.ea (at_ .rsi (slotOff k)) = bufAt p (slotOff k) := by
    rw [ea_at, ub.other _ (by decide), ua.other _ (by decide), hsi]
  refine WP.block_cons_iff.mpr ⟨_, store32_exec (by rw [ea, ub.wr, ua.wr]; exact ho), ?_⟩
  change WP isa (.block [.store32 (at_ .rsi (slotOff k)) .rcx])
    {b with mem := b.mem.writeW (b.ea (at_ .rdi (4 * k))) ((b.gpr .rcx).setWidth 32)} _
  rw [ea, val32]
  refine WP.block_cons_iff.mpr ⟨_, store32_exec (by
    change InRegions b.wr (b.ea (at_ .rsi (slotOff k))) 4
    rw [es, ub.wr, ua.wr]; exact hs), WP.block_nil ?_⟩
  refine ⟨?_, ub.rd.trans ua.rd, ub.wr.trans ua.wr, val,
    fun r hr => (ub.other r hr).trans (ua.other r hr)⟩
  change (b.mem.writeW _ _).writeW (b.ea (at_ .rsi (slotOff k))) _ = _
  rw [es, val32, ub.mem, ua.mem]

def tempR (p : Addr) : Region := ⟨bufAt p 56, 8⟩

/-- The index of word `k`'s slot (`slotOff k = 4 (sIdx k)`): `n` for `slotWord n`. -/
abbrev sIdx (k : Nat) : Nat := (k + 4) % 16 % 7

theorem sIdx_ne (j : Nat) (hj : j < 16) (k : Nat) (hk : k < 16) (h₁ : ¬ inReg j) (h₂ : ¬ inReg k)
    (e : j ≠ k) : sIdx j ≠ sIdx k := by
  simp only [sIdx]; rcases nr h₁ with rfl | h₁ <;> rcases nr h₂ with rfl | h₂ <;> omega

theorem slotWord_facts : ∀ n < 5, slotWord n < 16 ∧ ¬ inReg (slotWord n) ∧ sIdx (slotWord n) = n := by
  decide

structure XorSlotsInv (p d src : Addr) (v x : Vector Word 16) (s₀ : State) (n : Nat) (s : State) : Prop where
  regs : ∀ j (hj : inReg j), j ≠ 0 →
    s.gpr (wreg j) = ((v[j]'(by omega_using [hj.1])) ^^^ (x[j]'(by omega_using [hj.1]))).setWidth 64
  slots : ∀ j (hj : j < 16), ¬ inReg j → s.mem.readW (bufAt p (slotOff j)) 32 =
    if sIdx j < n then v[j] ^^^ x[j] else v[j]
  out : ∀ j (hj : j < 16), (inReg j ∨ sIdx j < n) → s.mem.readW (bufAt d (4 * j)) 32 = v[j] ^^^ x[j]
  zero : s.mem.readW (bufAt p 56) 64 = ((v[0]) ^^^ (x[0])).setWidth 64
  frame : Frame [bR d, scR p] s₀.mem s.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  rdi : s.gpr .rdi = d
  rsi : s.gpr .rsi = p
  rax : s.gpr .rax = src
  rsp : s.gpr .rsp = s₀.gpr .rsp
  tight : Frame [bR d, slotR p, tempR p] s₀.mem s.mem

theorem xor_slots_step {p d src : Addr} {v x : Vector Word 16} {s₀ s : State} {n : Nat}
    (hn : n < 5) (h : XorSlotsInv p d src v x s₀ n s)
    (hx : ∀ j (hj : j < 16), s₀.mem.readW (bufAt src (4 * j)) 32 = x[j])
    (hi : bR src ∈ s₀.rd ++ s₀.wr) (hb : bR d ∈ s₀.wr) (hs : scR p ∈ s₀.wr)
    (hd : (bR d).Disjoint (scR p)) (hsd : (bR src).Disjoint (bR d))
    (hss : (bR src).Disjoint (scR p)) :
    WP isa (.block (fusedXorSlot (slotWord n))) s (XorSlotsInv p d src v x s₀ (n + 1)) := by
  obtain ⟨hk, hkr, hki⟩ := slotWord_facts n hn
  generalize slotWord n = k at hk hkr hki ⊢
  have hv : s.mem.readW (bufAt p (slotOff k)) 32 = v[k] := by
    rw [h.slots _ hk hkr, ite_eq_right (by omega_using [hki])]
  have xi : s.mem.readW (bufAt src (4 * k)) 32 = x[k] := by
    rw [h.frame.readW (r := bR src) (contains_off (by omega_using [hk]) (by omega_using [hk])) (fun R hR => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact hsd
      · exact hss) (by decide), hx _ hk]
  refine WP.mono (xor_slot hk h.rsi h.rdi h.rax hv xi
    (by rw [h.wr]; exact out_sc hs (by simp only [slotOff]; omega_using [hk]))
    (by rw [h.rd, h.wr]; exact ⟨_, hi, contains_off (by omega_using [hk]) (by omega_using [hk])⟩)
    (by rw [h.wr]; exact out_b hb (by omega_using [hk]))) fun t ⟨mt, rd, wr, _, gr⟩ => ?_
  have mm : t.mem = finishMem p d k (v[k] ^^^ x[k]) s.mem := by
    rw [finishMem, ite_eq_right hkr]; exact mt
  have ds : (bR d).Disjoint (slotR p) := hd.sub_right (Region.sub_prefix (by decide))
  refine ⟨fun j hj hj0 => ?_, fun j hj hj12 => ?_, fun j hj hjn => ?_, ?_, ?_,
    rd.trans h.rd, wr.trans h.wr, (gr _ (by decide)).trans h.rdi,
    (gr _ (by decide)).trans h.rsi, (gr _ (by decide)).trans h.rax, (gr _ (by decide)).trans h.rsp, ?_⟩
  · rw [gr _ (fun e => hj0 (wreg_inj j hj.1 0 (by decide) e)), h.regs j hj hj0]
  · rw [mt]
    by_cases e : j = k
    · subst j; rw [Mem.readW_writeW_self32, ite_eq_left (by omega_using [hki])]
    · rw [readW_writeW_off _ _ _ (by omega_using []) (by simp only [slotOff]; omega_using [hj])
        (by simp only [slotOff]; omega_using [hk, nr hkr]) (by omega_using [slot_apart j hj k hk hj12 hkr e])]
      rw [Mem.readW_writeW_sep (ds.symm.sep
        (contains_off (by simp only [slotOff]; omega_using [hj, nr hj12]) (by simp only [slotOff]; omega_using [hj, nr hj12]))
        (contains_off (by omega_using [hk]) (by omega_using [hk]))) (by decide), h.slots j hj hj12]
      by_cases hjn : sIdx j < n
      · rw [ite_eq_left hjn, ite_eq_left (by omega_using [hjn])]
      · rw [ite_eq_right hjn, ite_eq_right (by omega_using [hjn, hki, sIdx_ne j hj k hk hj12 hkr e])]
  · rw [mm, finishMem_out ds hk _ _ j hj]
    by_cases e : k = j
    · subst j; rw [ite_eq_left rfl]
    · rw [ite_eq_right e]
      refine h.out j hj (hjn.elim Or.inl fun hl => ?_)
      by_cases hr : inReg j
      · exact Or.inl hr
      · exact Or.inr (by omega_using [hl, hki, sIdx_ne j hj k hk hr hkr (Ne.symm e)])
  · rw [mt]
    rw [Mem.readW_writeW_sep (off_sep p (by decide) (by simp only [slotOff]; omega_using [hk])
      (by decide) (by decide) (by simp only [slotOff]; omega_using [hk])) (by decide)]
    rw [Mem.readW_writeW_sep (hd.symm.sep (contains_off (by decide) (by decide))
      (contains_off (by omega_using [hk]) (by omega_using [hk]))) (by decide), h.zero]
  · rw [mm]
    exact h.frame.trans ((finishMem_frame p d hk _ _).sub fun R hR => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact ⟨bR d, by simp, fun _ h => h⟩
      · exact ⟨scR p, by simp, Region.sub_prefix (by decide)⟩)
  · rw [mm]
    exact h.tight.trans ((finishMem_frame p d hk _ _).sub fun R hR => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact ⟨bR d, by simp, fun _ h => h⟩
      · exact ⟨slotR p, by simp, fun _ h => h⟩)


theorem xor_ok {p d src : Addr} {v x : Vector Word 16} {s : State} (h : Words p v s)
    (hx : ∀ j (hj : j < 16), s.mem.readW (bufAt src (4 * j)) 32 = x[j])
    (hi : bR src ∈ s.rd ++ s.wr) (hb : bR d ∈ s.wr) (hs : scR p ∈ s.wr)
    (hd : (bR d).Disjoint (scR p)) (hsd : (bR src).Disjoint (bR d))
    (hss : (bR src).Disjoint (scR p)) (hdi : s.gpr .rdi = d) (ha : s.gpr .rax = src) :
    WP isa (.block fusedXor) s fun t =>
      Words p (v.zipWith (· ^^^ ·) x) t ∧
      (∀ j (hj : j < 16), t.mem.readW (bufAt d (4 * j)) 32 = v[j] ^^^ x[j]) ∧
      Frame [bR d, slotR p, tempR p] s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rdi = d ∧ t.gpr .rsp = s.gpr .rsp := by
  have hzero : xorPrefix v x 0 = v := by ext j hj; simp [xorPrefix]
  have ini : XorRegsInv p d src v x s 0 s :=
    ⟨by rw [hzero]; exact h, fun _ _ hj => by omega_using [hj], by decide, Frame.refl _ _, rfl, rfl, hdi, ha, rfl⟩
  have hdslot : (bR d).Disjoint (slotR p) := hd.sub_right (Region.sub_prefix (by decide))
  unfold fusedXor
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (f := fusedXorWord) (N := 12)
    (XorRegsInv p d src v x s) (fun k t hk ht => xor_regs_step hk ht hx hi hb hdslot hsd)
    12 (Nat.le_refl _) s ini) fun a aa => ?_
  have zero : a.gpr .rcx = (v[0] ^^^ x[0]).setWidth 64 := by
    have := aa.words.regs 0 (by decide)
    simpa [wreg, xorPrefix] using this
  refine Proof.MdStream.X86_64.wp_store (a := bufAt p 56) (by rw [ea_at, aa.words.rsi])
    (by rw [aa.wr]; exact out_sc hs (by decide)) fun b gb mb rb wb => WP.block_nil ?_
  rw [zero] at mb
  have ib : XorSlotsInv p d src v x s 0 b := by
    refine ⟨fun j hj hj0 => ?_, fun j hj hj12 => ?_, fun j hj hjn => ?_, ?_, ?_,
      rb.trans aa.rd, wb.trans aa.wr, by rw [gb, aa.rdi], by rw [gb, aa.words.rsi],
      by rw [gb, aa.rax], by rw [gb, aa.rsp], ?_⟩
    · rw [gb, aa.words.regs j hj]
      simp only [xorPrefix, Vector.getElem_ofFn, ite_eq_left (show j < 12 ∧ inReg j from ⟨hj.1, hj⟩)]
      rfl
    · rw [mb, readW_writeW_off _ _ _ (by decide) (by simp only [slotOff]; omega_using [hj])
        (by decide) (by simp only [slotOff]; omega_using [hj]), aa.words.slots j hj hj12]
      simp only [xorPrefix, Vector.getElem_ofFn, ite_eq_right (show ¬ (j < 12 ∧ inReg j) from fun h => hj12 h.2),
        ite_eq_right (Nat.not_lt_zero _)]
      rfl
    · have hjr : inReg j := by omega_using [hjn]
      rw [mb, Mem.readW_writeW_sep (hd.sep (contains_off (by omega_using [hj]) (by omega_using [hj]))
        (contains_off (by decide) (by decide))) (by decide)]
      exact aa.out j hj (by omega_using [hjr]) hjr
    · rw [mb, Mem.readW_writeW_self64]
    · rw [mb]
      exact (aa.frame.sub (fun R hR => ⟨R, by simp only [List.mem_singleton] at hR; subst R; simp,
        fun _ h => h⟩)).writeW (r := scR p) (by simp) _ (contains_off (by decide) (by decide))
    · rw [mb]
      exact (aa.frame.sub (fun R hR => ⟨R, by simp only [List.mem_singleton] at hR; subst R; simp,
        fun _ h => h⟩)).writeW (r := tempR p) (by simp) _ (Region.contains_self _ _)
  refine WP.mono (wp_range_flatMap (M := isa) (f := fun k => fusedXorSlot (slotWord k)) (N := 5)
    (XorSlotsInv p d src v x s) (fun k t hk ht => xor_slots_step hk ht hx hi hb hs hd hsd hss)
    5 (Nat.le_refl _) b ib) fun c cc => ?_
  refine Proof.MdStream.X86_64.wp_movm (a := bufAt p 56) (by rw [ea_at, cc.rsi])
    (by rw [cc.rd, cc.wr]; exact VG.Proof.Scrypt.Memory.InRegions.right (out_sc hs (by decide)))
    fun t u => WP.block_nil ?_
  refine ⟨⟨fun j hj => ?_, fun j hj hj12 => ?_, (u.other _ (by decide)).trans cc.rsi⟩,
    fun j hj => ?_, u.mem ▸ cc.tight, u.rd.trans cc.rd, u.wr.trans cc.wr,
    (u.other _ (by decide)).trans cc.rdi, (u.other _ (by decide)).trans cc.rsp⟩
  · simp only [Vector.getElem_zipWith]
    by_cases e : j = 0
    · subst j; rw [show wreg 0 = Reg.rcx from rfl, u.gpr, cc.zero]
    · rw [u.other _ (fun e' => e (wreg_inj j hj.1 0 (by decide) e')), cc.regs j hj e]
  · rw [u.mem, cc.slots j hj hj12, ite_eq_left (by simp only [sIdx]; omega_using [hj, nr hj12])]
    simp only [Vector.getElem_zipWith]
  · rw [u.mem]; exact cc.out j hj (by simp only [sIdx]; omega_using [hj])

theorem core_ok {p d src : Addr} {v x : Vector Word 16} {s : State} (h : Words p v s)
    (hx : ∀ j (hj : j < 16), s.mem.readW (bufAt src (4 * j)) 32 = x[j])
    (hi : bR src ∈ s.rd ++ s.wr) (hb : bR d ∈ s.wr) (hs : scR p ∈ s.wr)
    (hd : (bR d).Disjoint (scR p)) (hsd : (bR src).Disjoint (bR d))
    (hss : (bR src).Disjoint (scR p)) (hdi : s.gpr .rdi = d) (ha : s.gpr .rax = src) :
    WP isa fusedCore s fun t =>
      Words p (Spec.Scrypt.core (v.zipWith (· ^^^ ·) x)) t ∧
      (∀ j (hj : j < 16), t.mem.readW (bufAt d (4 * j)) 32 =
        (Spec.Scrypt.core (v.zipWith (· ^^^ ·) x))[j]) ∧
      Frame [bR d, slotR p, tempR p] s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rdi = d ∧ t.gpr .rsp = s.gpr .rsp := by
  unfold fusedCore
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (xor_ok h hx hi hb hs hd hsd hss hdi ha)
    fun a ⟨wa, oa, fa, ra, wra, da, spa⟩ => WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩))
  have wa' : Words p (v.zipWith (· ^^^ ·) x) (a.setXmm .xmm0 ((0 : BitVec 64) ++ a.gpr .rdi)) :=
    ⟨wa.regs, wa.slots, wa.rsi⟩
  refine WP.mono (WP.xKeep (x := .xmm0) (by decide) (wa'.enter (by exact wra ▸ hs)))
    fun e ⟨⟨re, me, rde, wre, spe⟩, xe⟩ => ?_
  refine WP.seq (WP.mono (WP.xKeep (x := .xmm0) (by decide) (rounds_ok re (by rw [wre]; exact wra ▸ hs) 4))
    fun b ⟨hr, xb⟩ => ?_)
  have sep : (bR d).Disjoint (slotR p) := hd.sub_right (Region.sub_prefix (by decide))
  have hxe : e.xmm .xmm0 = (0 : BitVec 64) ++ d := by
    rw [xe]
    show (a.setXmm .xmm0 ((0 : BitVec 64) ++ a.gpr .rdi)).xmm .xmm0 = _
    rw [RegUpd.xmm_setXmm_self, da]
  rw [WP.block_append_iff]
  refine WP.mono (Words.exit hr (by rw [hr.wr, wre]; exact wra ▸ hs) (xb.trans hxe))
    fun c ⟨wc, dc, fc, rc, wrc, spc⟩ => ?_
  have ob : ∀ j (hj : j < 16), c.mem.readW (bufAt d (4 * j)) 32 = (v.zipWith (· ^^^ ·) x)[j] := by
    intro j hj
    have hsep : ∀ R ∈ [slotR p], (⟨bufAt d (4 * j), 4⟩ : Region).Disjoint R := fun R hR => by
      simp only [List.mem_singleton] at hR; subst R
      exact sep.sub_left (by simpa only [bufAt, ofInt_natCast] using
        (Offset.sub_base d (d := 4 * j) (n := 4) (k := 64) (by omega_using [hj])))
    rw [fc.readW (Region.contains_self _ _) hsep (by decide), hr.frame.readW (Region.contains_self _ _) hsep (by decide),
      me]
    exact (oa j hj).trans (by simp only [Vector.getElem_zipWith])
  refine WP.mono (finish_ok wc ob (by rw [wrc, hr.wr, wre]; exact wra ▸ hs)
    (by rw [wrc, hr.wr, wre]; exact wra ▸ hb) sep dc) fun t ⟨wt, ot, ft, rt, wrt, dt, spt⟩ => ?_
  have sl : ∀ R ∈ [slotR p], ∃ R' ∈ [bR d, slotR p, tempR p], Region.Sub R R' := fun R hR => by
    simp only [List.mem_singleton] at hR; subst R
    exact ⟨slotR p, by simp, fun _ h => h⟩
  have fe : Frame [bR d, slotR p, tempR p] s.mem e.mem := by rw [me]; exact fa
  refine ⟨wt, ?_, fe.trans (((hr.frame.sub sl).trans (fc.sub sl)).trans (ft.sub ?_)),
    rt.trans (rc.trans (hr.rd.trans (rde.trans ra))),
    wrt.trans (wrc.trans (hr.wr.trans (wre.trans wra))), dt,
    spt.trans (spc.trans (hr.rsp.trans (spe.trans spa)))⟩
  · intro j hj
    rw [ot j hj]
    simp only [Spec.Scrypt.core, Vector.getElem_zipWith]
  · intro R hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact ⟨bR d, by simp, fun _ h => h⟩
    · exact ⟨slotR p, by simp, fun _ h => h⟩

theorem core_rel : RelCT isa
    (fun s t => s.gpr .rax = t.gpr .rax ∧ s.gpr .rdi = t.gpr .rdi ∧ s.gpr .rsi = t.gpr .rsi)
    fusedCore (fun _ _ => True) :=
  RelCT.taint (A := taint) (Taint.ofRegs [.rax, .rdi, .rsi])
    (fun _ _ h => Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2) (by taint_decide)

end VG.Proof.Scrypt.X86_64.Retained

end

end

/-! Public loop metadata for the scalar core's retained-state BlockMix loop. -/

@[expose] public section

namespace VG.Proof.Scrypt.X86_64.Retained
open VG VG.X86_64 VG.Impl.Scrypt.X86_64

structure Meta (p b e o count : Addr) (m : Mem) : Prop where
  input : m.readW (bufAt p 24) 64 = b
  even : m.readW (bufAt p 32) 64 = e
  odd : m.readW (bufAt p 40) 64 = o
  count : m.readW (bufAt p 48) 64 = count

theorem meta_disjoint (p : Addr) {off : Nat} (h : off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48) :
    (⟨bufAt p off, 8⟩ : Region).Disjoint (slotR p) ∧
      (⟨bufAt p off, 8⟩ : Region).Disjoint (tempR p) := by
  have first : (⟨bufAt p off, 8⟩ : Region).Disjoint (slotR p) := by
    simpa [bufAt, ofInt_natCast, slotR] using
      (Offset.disjoint p (d := off) (n := 8) (e := 0) (k := 20)
        (by rcases h with rfl | rfl | rfl | rfl <;> decide)
        (by rcases h with rfl | rfl | rfl | rfl <;> decide) (by decide))
  refine ⟨first, ?_⟩
  simpa only [bufAt, ofInt_natCast, tempR] using
    (Offset.disjoint p (d := off) (n := 8) (e := 56) (k := 8)
      (by rcases h with rfl | rfl | rfl | rfl <;> decide)
      (by rcases h with rfl | rfl | rfl | rfl <;> decide) (by decide))

theorem Meta.frame {p b e o count d : Addr} {m m' : Mem} (h : Meta p b e o count m)
    (hd : (bR d).Disjoint (scR p))
    (hf : Frame [bR d, slotR p, tempR p] m m') : Meta p b e o count m' := by
  have keep : ∀ off, (off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48) →
      m'.readW (bufAt p off) 64 = m.readW (bufAt p off) 64 := by
    intro off ho
    have sub : Region.Sub ⟨bufAt p off, 8⟩ (scR p) := by
      simpa only [bufAt, ofInt_natCast] using Offset.sub_base p (d := off) (n := 8) (k := 64)
        (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
    refine hf.readW (Region.contains_self _ _) (fun R hR => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact hd.symm.sub_left sub
    · exact (meta_disjoint p ho).1
    · exact (meta_disjoint p ho).2
  exact ⟨(keep 24 (by simp)).trans h.input, (keep 32 (by simp)).trans h.even,
    (keep 40 (by simp)).trans h.odd, (keep 48 (by simp)).trans h.count⟩

open VG.Spec.Scrypt (Word bytesAt)
open VG.Spec.Pbkdf2 (xorBytes)

def memWords (m : Mem) (p : Addr) : Vector Word 16 :=
  Vector.ofFn fun j => m.readW (bufAt p (4 * j.1)) 32

theorem word_xor (a b : List Byte) (ha : a.length = 64) (hb : b.length = 64) {j : Nat} (hj : j < 16) :
    Spec.Scrypt.wordLE (xorBytes a b) j = Spec.Scrypt.wordLE a j ^^^ Spec.Scrypt.wordLE b j := by
  have get : ∀ k < 64, (xorBytes a b).getD k 0 = a.getD k 0 ^^^ b.getD k 0 := by
    intro k hk
    rw [← List.getElem_eq_getD (h := by simp only [xorBytes, List.length_zipWith, ha, hb]; omega_using [hk]),
      ← List.getElem_eq_getD (l := a) (i := k) (h := by omega_using [ha, hk]), ← List.getElem_eq_getD (l := b) (i := k) (h := by omega_using [hb, hk])]
    exact List.getElem_zipWith
  simp only [Spec.Scrypt.wordLE, get _ (by omega_using [hj] : 4 * j + 3 < 64),
    get _ (by omega_using [hj] : 4 * j + 2 < 64), get _ (by omega_using [hj] : 4 * j + 1 < 64),
    get _ (by omega_using [hj] : 4 * j < 64)]
  ext i
  simp only [BitVec.getElem_append, BitVec.getElem_xor]
  by_cases h0 : i < 8
  · simp only [h0, dite_true]
  · simp only [h0, dite_false]
    by_cases h1 : i - 8 < 8
    · simp only [h1, dite_true]
    · simp only [h1, dite_false]
      by_cases h2 : i - 8 - 8 < 8
      · simp only [h2, dite_true]
      · simp only [h2, dite_false]

theorem words_xor (m : Mem) (a b : Addr) :
    (Vector.ofFn fun j : Fin 16 => Spec.Scrypt.wordLE (xorBytes (bytesAt m a 64) (bytesAt m b 64)) j.1) =
      (memWords m a).zipWith (· ^^^ ·) (memWords m b) := by
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn, Vector.getElem_zipWith, memWords]
  rw [word_xor _ _ (Memory.bytesAt_length _ _ _) (Memory.bytesAt_length _ _ _) hj,
    wordLE_bytesAt _ _ (by omega_using [hj]), wordLE_bytesAt _ _ (by omega_using [hj])]
  simp only [bufAt, ofInt_natCast]

theorem core_bytes {m m' : Mem} {a b d : Addr}
    (h : ∀ j (hj : j < 16), m'.readW (bufAt d (4 * j)) 32 =
      (Spec.Scrypt.core ((memWords m a).zipWith (· ^^^ ·) (memWords m b)))[j]) :
    bytesAt m' d 64 = Spec.Scrypt.salsa (xorBytes (bytesAt m a 64) (bytesAt m b 64)) := by
  rw [Spec.Scrypt.salsa, words_xor]
  exact bytesAt_eq_serialize _ _ _ fun j hj => by simpa only [bufAt, ofInt_natCast] using h j hj

theorem core_widen {p d src prev : Addr} {s : State}
    (h : Words p (memWords s.mem prev) s)
    (hi : InRegions (s.rd ++ s.wr) src 64) (hb : InRegions s.wr d 64) (hs : InRegions s.wr p 64)
    (hd : (bR d).Disjoint (scR p)) (hsd : (bR src).Disjoint (bR d))
    (hss : (bR src).Disjoint (scR p)) (hdi : s.gpr .rdi = d) (ha : s.gpr .rax = src) :
    WP isa fusedCore s fun t =>
      Words p (memWords t.mem d) t ∧
      bytesAt t.mem d 64 = Spec.Scrypt.salsa (xorBytes (bytesAt s.mem prev 64) (bytesAt s.mem src 64)) ∧
      Frame [bR d, slotR p, tempR p] s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rdi = d ∧ t.gpr .rsp = s.gpr .rsp := by
  let q := s.withRegions [bR src] [bR d, scR p]
  have hq : Words p (memWords s.mem prev) q := ⟨h.regs, h.slots, h.rsi⟩
  obtain ⟨tr, t, ex, wt, ot, ft, _, _, dt, st⟩ := core_ok (p := p) (d := d) (src := src) (s := q)
    (v := memWords s.mem prev) (x := memWords s.mem src) hq
    (fun j hj => by simp only [q, State.withRegions_mem, memWords, Vector.getElem_ofFn])
    (by simp only [q, State.withRegions_rd, State.withRegions_wr]; simp)
    (by simp only [q, State.withRegions_wr]; simp) (by simp only [q, State.withRegions_wr]; simp) hd hsd hss hdi ha
  have cw : Covers [bR d, scR p] s.wr := Covers.pair (Covers.one hb) (Covers.one hs)
  have cr : Covers ([bR src] ++ [bR d, scR p]) (s.rd ++ s.wr) :=
    Covers.append_left (Covers.one hi) cw.right
  have ex' := VG.X86_64.Exec.widen ex (rd := s.rd) (wr := s.wr) cr cw
  have eq : q.withRegions s.rd s.wr = s := by simp [q, State.withRegions]
  rw [eq] at ex'
  have words : memWords t.mem d = Spec.Scrypt.core
      ((memWords s.mem prev).zipWith (· ^^^ ·) (memWords s.mem src)) := by
    apply Vector.ext
    intro j hj
    simp only [memWords, Vector.getElem_ofFn]
    exact ot j hj
  refine ⟨tr, t.withRegions s.rd s.wr, ex', ?_, core_bytes (m := s.mem) (m' := t.mem) (a := prev) (b := src) (d := d) ot, ft, rfl, rfl, dt, st⟩
  change Words p (memWords t.mem d) (t.withRegions s.rd s.wr)
  rw [words]
  exact ⟨wt.regs, wt.slots, wt.rsi⟩
end VG.Proof.Scrypt.X86_64.Retained
