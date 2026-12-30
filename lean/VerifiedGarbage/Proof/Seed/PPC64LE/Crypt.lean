module

-- separate module: the proof of the block functions is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Seed.PPC64LE.Round
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Seed.Memory
import VerifiedGarbage.Proof.VBlocks.PPC64LE.Copy

/-!
# SEED's cipher on PPC64LE's vector registers

`crypt_wp`: `crypt` (`Impl/Seed/PPC64LE/Layers.lean`) around any code that
loads the groups and stores them does sixteen rounds on each. `words_quad`
and `stored_block` read the groups' words as blocks.
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.Seed.PPC64LE VG.Proof.Seed
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

/-! ## Blocks and words -/

/-- The words `loadGroups` reads are the block's. -/
theorem words_quad {f : VSR → BitVec 128} {j e : Nat} {m : Mem} {p : Addr}
    (h : ∀ w < 4, lane f j e w = rev32 (m.readW (p + BitVec.ofNat 64 (4 * w)) 32)) :
    quadOf f j e = decodeQ (Spec.Seed.blockAt m p) := by
  rw [decodeQ_blockAt, quadOf, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  rfl

/-- The block that `storeGroups` writes, `R` first. -/
theorem stored_block {f : VSR → BitVec 128} {j e : Nat} {m : Mem} {p : Addr}
    (h : ∀ i < 4, m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = rev32 (lane f j e (outWord i))) :
    Spec.Seed.blockAt m p = encodeSwapped (quadOf f j e) := by
  apply Vector.ext
  intro i hi
  have b : m (p + BitVec.ofNat 64 i) = (m.readW (p + BitVec.ofNat 64 (4 * (i / 4))) 32).extractLsb' (8 * (i % 4)) 8 := by
    have := Mem.extractLsb'_read m (p + BitVec.ofNat 64 (4 * (i / 4))) (n := 4) (by omega : i % 4 < 4)
    rw [VG.Offset.add_add, show 4 * (i / 4) + i % 4 = i by omega] at this
    exact this.symm
  simp only [Spec.Seed.blockAt, encodeSwapped, Vector.getElem_ofFn]
  rw [b, h _ (by omega), rev32_byte _ (by omega)]
  have e8 : ∀ (x : BitVec 32) (k : Nat), x.extractLsb' k 8 = (x >>> k).setWidth 8 := fun x k => by
    apply BitVec.eq_of_getLsbD_eq; intro r hr; simp [BitVec.getLsbD_ushiftRight, hr]
  rw [e8]
  rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3) with h | h | h | h <;> rw [h] <;> rfl

/-! ## The round keys -/

/-- The step of the key pointer. -/
def stepW : Spec.Seed.Direction → BitVec 64
  | .encrypt => 8
  | .decrypt => -8

/-- Where round `j + 1`'s key is, from `p`. -/
def kp (d : Spec.Seed.Direction) (p : Addr) (j : Nat) : Addr := p + BitVec.ofNat 64 j * stepW d

theorem kp_succ (d : Spec.Seed.Direction) (p : Addr) (j : Nat) : kp d p j + stepW d = kp d p (j + 1) := by
  simp only [kp, BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul]

theorem stepW_shl (d : Spec.Seed.Direction) : stepW d <<< 4 = BitVec.ofNat 64 16 * stepW d := by
  cases d <;> decide

theorem kp_back (d : Spec.Seed.Direction) (p : Addr) : kp d p 16 - BitVec.ofNat 64 16 * stepW d = p := by
  rw [kp, BitVec.add_sub_cancel]

/-- The round keys, read from memory `m`. -/
def keysAt (d : Spec.Seed.Direction) (m : Mem) (p : Addr) (j : Nat) : Spec.Seed.Word × Spec.Seed.Word :=
  (m.readW (kp d p j) 32, m.readW (kp d p j + 4) 32)

/-- The keys can be read. -/
def KeysOk (d : Spec.Seed.Direction) (s : State) (p : Addr) : Prop :=
  ∀ j < 16, InRegions (s.rd ++ s.wr) (kp d p j) 8

/-- The halves of a round key in memory. -/
theorem keysAt_read (d : Spec.Seed.Direction) (m : Mem) (p : Addr) (j : Nat) :
    keysAt d m p j = ((m.readW (kp d p j) 64).extractLsb' 0 32, (m.readW (kp d p j) 64).extractLsb' 32 32) := by
  have lo := read_extract m (kp d p j) (n := 8) (k := 0) (l := 4) (by omega)
  have hi := read_extract m (kp d p j) (n := 8) (k := 4) (l := 4) (by omega)
  simp only [keysAt, Mem.readW, BitVec.setWidth_eq]
  refine Prod.ext ?_ hi.symm
  rw [show kp d p j + BitVec.ofNat 64 0 = kp d p j from BitVec.add_zero _] at lo
  exact lo.symm

/-! ## The tables -/

theorem tval_ok : (TabOk (tblv tableWords 0) ctl0 ∧ TabOk (tblv tableWords 1) ctl1 ∧ TabOk (tblv tableWords 2) ctlHi ∧
      TabOk (tblv tableWords 3) ctlLo) ∧
    TabOk (tblv tableWords 4) inLo ∧ TabOk (tblv tableWords 5) inHi ∧ TabOk (tblv tableWords 6) out0Lo ∧
      TabOk (tblv tableWords 7) out1Lo ∧ TabOk (tblv tableWords 8) out0Hi ∧ TabOk (tblv tableWords 9) out1Hi := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro j hj; revert j; decide)

theorem mval_ok : Const nibF (tblv tableWords 10) ∧ Const maskA (tblv tableWords 11) ∧ Const maskB (tblv tableWords 12) := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro j hj; revert j; decide)

theorem loadCtls_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa loadCtls s = some t ∧ Same [.r11] ctlRegs s t ∧ t.mem = s.mem ∧ Ctls t.readX := by
  obtain ⟨t, e, sm, m, v⟩ := loadTbls_run (ws := tableWords) [.v3, .v4, .v5, .v6] 0 s h10 (by decide) (by decide) (by decide)
  obtain ⟨⟨a, b, c, d⟩, -⟩ := tval_ok
  refine ⟨t, e, sm, m, ?_, ?_, ?_, ?_⟩
  · rw [v 0 _ rfl]; exact a
  · rw [v 1 _ rfl]; exact b
  · rw [v 2 _ rfl]; exact c
  · rw [v 3 _ rfl]; exact d

theorem loadConsts_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa loadConsts s = some t ∧ Same [.r11] consts s t ∧ t.mem = s.mem ∧ Regs t.readX := by
  obtain ⟨a, ea, sa, ma, v⟩ := loadTbls_run (ws := tableWords) cregs 4 s h10 (by decide) (by decide) (by decide)
  let b := a.writeX (.v .v7) (ofVWords fun _ => BitVec.ofInt 32 (-4))
  let c := b.writeX (.v .v8) (ofVWords fun _ => BitVec.ofInt 32 (-8))
  have keep : ∀ x, x ≠ .v .v7 → x ≠ .v .v8 → c.readX x = a.readX x := fun x h7 h8 =>
    (readX_writeX_of_ne _ _ h8).trans (readX_writeX_of_ne _ _ h7)
  obtain ⟨-, w0, w1, w2, w3, w4, w5⟩ := tval_ok
  obtain ⟨m0, m1, m2⟩ := mval_ok
  refine ⟨c, run_append ea ?_, (sa.imp (fun _ h => h) (by decide)).trans (((Same.writeX a _ _).imp nil_sub (by decide)).trans
    ((Same.writeX b _ _).imp nil_sub (by decide))), ma, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [runBlock_cons, exec_splatImm (by decide), runStep_some, runBlock_cons, exec_splatImm (by decide), runStep_some, runBlock_nil]
  · rw [keep _ (by decide) (by decide), v 0 _ rfl]; exact w0
  · rw [keep _ (by decide) (by decide), v 1 _ rfl]; exact w1
  · rw [keep _ (by decide) (by decide), v 2 _ rfl]; exact w2
  · rw [keep _ (by decide) (by decide), v 3 _ rfl]; exact w3
  · rw [keep _ (by decide) (by decide), v 4 _ rfl]; exact w4
  · rw [keep _ (by decide) (by decide), v 5 _ rfl]; exact w5
  · rw [keep _ (by decide) (by decide), v 6 _ rfl]; exact m0
  · rw [keep _ (by decide) (by decide), v 7 _ rfl]; exact m1
  · rw [keep _ (by decide) (by decide), v 8 _ rfl]; exact m2
  · rw [show c.readX (.v .v7) = b.readX (.v .v7) from readX_writeX_of_ne _ _ (by decide), readX_writeX_self]
    exact count_splat (by decide)
  · rw [readX_writeX_self]; exact count_splat (by decide)

/-! ## The rounds -/

/-- The registers sixteen rounds of `n` groups write. -/
def rch (n : Nat) : List VSR := .v .v3 :: .v .v4 :: (xs n ++ rtmps)

theorem rch_consts {n : Nat} (hn : n ≤ 4) : ∀ x ∈ consts, x ∉ rch n := fun x h hm => by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact absurd h (by decide)
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd h (by decide)
    · exact key_rtmps (.inl h) hn hm

/-- After `16 - m` rounds, with `m` left. -/
structure RInv (d : Spec.Seed.Direction) (n : Nat) (s : State) (m : Nat) (t : State) : Prop where
  pos : 1 ≤ m ∧ m ≤ 16
  same : Same [.r3, .r6, .r11] (rch n) s t
  mem : t.mem = s.mem
  regs : Regs t.readX
  r3 : t.gpr .r3 = kp d (s.gpr .r3) (16 - m)
  r6 : t.gpr .r6 = BitVec.ofNat 64 m
  quads : ∀ j < n, ∀ e < 4, quadOf t.readX j e = roundsN (keysAt d s.mem (s.gpr .r3)) (16 - m) (quadOf s.readX j e)

theorem rounds_wp {d : Spec.Seed.Direction} {n : Nat} (hn : n ≤ 4) {stride : Reg} (hs : stride ∉ [Reg.r3, .r6, .r11]) {s : State}
    (h : Regs s.readX) (hk : KeysOk d s (s.gpr .r3)) (hst : s.gpr stride = stepW d) (h6 : s.gpr .r6 = BitVec.ofNat 64 16) :
    WP isa (.loop (.block (cryptRound stride n)) (.nonzero .d .r6)) s fun t =>
      Same [.r3, .r6, .r11] (rch n) s t ∧ t.mem = s.mem ∧ t.gpr .r3 = kp d (s.gpr .r3) 16 ∧
      ∀ j < n, ∀ e < 4, quadOf t.readX j e = roundsN (keysAt d s.mem (s.gpr .r3)) 16 (quadOf s.readX j e) := by
  refine WP.loop (M := isa) (RInv d n s) (fun m t inv => ?_) 16 s
    ⟨by decide, .refl _ _ s, rfl, h, by rw [Nat.sub_self]; exact ((congrArg (_ + ·) BitVec.zero_mul).trans (BitVec.add_zero _)).symm, h6, fun _ _ _ _ => rfl⟩
  obtain ⟨hm, st, mt, rt, t3, t6, qt⟩ := inv
  have tst : t.gpr stride = stepW d := (st.gpr _ hs).trans hst
  obtain ⟨a, ea, sa, ma, a3, k0, k1⟩ := roundKey_run (s := t) (stride := stride)
    (fun e => hs (by rw [e]; decide)) (by rw [t3, st.rd, st.wr]; exact hk _ (by omega)) rfl
  rw [t3, tst, kp_succ, show 16 - m + 1 = 16 - (m - 1) by omega] at a3
  rw [t3, mt] at k0 k1
  have ra : Regs a.readX := rt.congr fun x hx => sa.vec x fun hm => (show ∀ x ∈ consts, x ∉ [VSR.v .v3, .v .v4] by decide) x hx hm
  obtain ⟨b, eb, sb, mb, qb⟩ := (rounds1_run ra n hn).same
  let c := b.write .r6 (b.gpr .r6 - BitVec.ofNat 64 1)
  have xc : ∀ x, c.readX x = b.readX x := fun x => readX_write b _ _ x
  have sc : Same [.r3, .r6, .r11] (rch n) s c := st.trans ((sa.imp (by decide) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self).trans
    ((sb.imp nil_sub fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)).trans ((Same.write b _ _).imp (by decide) nil_sub)))
  have c3 : c.gpr .r3 = kp d (s.gpr .r3) (16 - (m - 1)) := by
    rw [gpr_write_of_ne _ _ (by decide), sb.gpr _ List.not_mem_nil, a3]
  have c6 : c.gpr .r6 = BitVec.ofNat 64 (m - 1) := by
    rw [gpr_write_self, sb.gpr _ List.not_mem_nil, sa.gpr _ (by decide), t6, VG.Offset.ofNat_sub_ofNat (by omega)]
  have mc : c.mem = s.mem := mb.trans (ma.trans mt)
  have qc : ∀ j < n, ∀ e < 4, quadOf c.readX j e = roundsN (keysAt d s.mem (s.gpr .r3)) (16 - (m - 1)) (quadOf s.readX j e) := by
    intro j hj e he
    rw [show 16 - (m - 1) = 16 - m + 1 by omega, roundsN_succ, ← qt j hj e he, keysAt_read, ← k0 e he, ← k1 e he]
    refine (quadOf_congr (fun x _ => xc x) e).trans ((qb j hj e he).trans (congrArg _ (quadOf_congr (fun x hx => ?_) e)))
    refine sa.vec x fun hm => ?_
    have w := gregs_word j (by omega) x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm.elim w.2.2.1 w.2.2.2
  refine WP.of_runBlock ⟨c, run_append (run_append ea eb) (by
    rw [runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]), ?_⟩
  have ev : isa.eval (.nonzero .d .r6) c = some !(BitVec.ofNat 64 (m - 1) == 0) := by rw [eval_nonzero_beq, c6]
  rcases (by omega : m = 1 ∨ 1 < m) with rfl | h1
  · exact .inl ⟨ev, sc, mc, c3, qc⟩
  · refine .inr ⟨ev.trans ?_, m - 1, by omega, by omega, sc, mc, rt.congr fun x hx => sc.vec x (rch_consts hn x hx) |>.trans
      (st.vec x (rch_consts hn x hx)).symm, c3, c6, qc⟩
    have : BitVec.ofNat 64 (m - 1) ≠ 0 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    rw [beq_eq_false_iff_ne.mpr this]; rfl

/-! ## The cipher -/

/-- The registers `crypt` writes. -/
def cryptGs : List Reg := [.r3, .r6, .r10, .r11]
def allX (n : Nat) : List VSR := consts ++ ctlRegs ++ rtmps ++ xs n

theorem bch_all (n : Nat) : ∀ x ∈ bch, x ∈ allX n := fun x hx =>
  List.mem_append_left _ ((show ∀ x ∈ bch, x ∈ consts ++ ctlRegs ++ rtmps by decide) x hx)

theorem xs_bch {n : Nat} (hn : n ≤ 4) : ∀ x ∈ xs n, x ∉ ctlRegs := fun x hx hc => by
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
  exact (gregs_apart j (by have := List.mem_range.mp hj; omega) x hx).2 hc

theorem crypt_wp {d : Spec.Seed.Direction} {n : Nat} (hn : n ≤ 4) {stride : Reg} (hs : stride ∉ cryptGs) {load store : List Instr}
    {s : State} (hk : KeysOk d s (s.gpr .r3)) (hst : s.gpr stride = stepW d) {q : Nat → Nat → Quad} {Q : State → Prop}
    (hl : ∀ a, Same cryptGs (allX n) s a → a.mem = s.mem → Ctls a.readX → ∃ b, runBlock isa load a = some b ∧
      Same [.r11] (xs n ++ bch) a b ∧ b.mem = a.mem ∧ ∀ j < n, ∀ e < 4, quadOf b.readX j e = q j e)
    (hw : ∀ c, Same cryptGs (allX n) s c → c.mem = s.mem → Ctls c.readX → c.gpr .r3 = kp d (s.gpr .r3) 16 →
      (∀ j < n, ∀ e < 4, quadOf c.readX j e = roundsN (keysAt d s.mem (s.gpr .r3)) 16 (q j e)) →
      ∃ t, runBlock isa store c = some t ∧ Q t) :
    WP isa (crypt stride n load store) s Q := by
  have mc : ∀ x ∈ consts, x ∈ allX n := fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
  have mt : ∀ x ∈ ctlRegs, x ∈ allX n := fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  obtain ⟨a, ea, sa, ma, a10⟩ := symAddr_run s (save := .r6) (d := .r10) (by decide) (by decide) tableSym
  obtain ⟨b, eb, sb, mb, cb⟩ := loadCtls_run a a10
  have b10 : b.gpr .r10 = b.syms tableSym := (sb.gpr _ (by decide)).trans (a10.trans (congrFun sb.syms.symm _))
  have tb : Same cryptGs (allX n) s b := (sa.imp (by decide) nil_sub).trans (sb.imp (by decide) mt)
  obtain ⟨c, ec, sc, mc', qc⟩ := hl b tb (mb.trans ma) cb
  have c10 : c.gpr .r10 = c.syms tableSym := (sc.gpr _ (by decide)).trans (b10.trans (congrFun sc.syms.symm _))
  obtain ⟨e, ee, se, me, re⟩ := loadConsts_run c c10
  let f := e.write .r6 (BitVec.ofNat 64 16)
  have xf : ∀ x, f.readX x = e.readX x := fun x => readX_write e _ _ x
  have sf : Same cryptGs (allX n) s f := tb.trans ((sc.imp (by decide) fun x hx => (List.mem_append.mp hx).elim
    (List.mem_append_right _) (bch_all n x)).trans ((se.imp (by decide) mc).trans ((Same.write e _ _).imp (by decide) nil_sub)))
  have mf : f.mem = s.mem := me.trans (mc'.trans (mb.trans ma))
  have f3 : f.gpr .r3 = s.gpr .r3 := by
    rw [gpr_write_of_ne _ _ (by decide), se.gpr _ (by decide), sc.gpr _ (by decide), sb.gpr _ (by decide), sa.gpr _ (by decide)]
  have f10 : f.gpr .r10 = f.syms tableSym := by
    rw [gpr_write_of_ne _ _ (by decide), se.gpr _ (by decide), c10]; exact congrFun se.syms.symm _
  refine WP.seq (WP.of_runBlock ⟨a, ea, WP.seq (WP.of_runBlock ⟨f, run_append (run_append (run_append eb ec) ee) (by
    rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil]), ?_⟩)⟩)
  refine WP.seq (WP.mono (rounds_wp (d := d) hn (fun h => hs ((by decide : ∀ r ∈ [Reg.r3, .r6, .r11], r ∈ cryptGs) _ h))
    (re.congr fun x _ => xf x) (by
      intro j hj; rw [f3, sf.rd, sf.wr]; exact hk j hj) ((sf.gpr _ hs).trans hst) (gpr_write_self e _ _)) fun g ⟨sg, mg, g3, qg⟩ => ?_)
  have g10 : g.gpr .r10 = g.syms tableSym := (sg.gpr _ (by decide)).trans (f10.trans (congrFun sg.syms.symm _))
  obtain ⟨u, eu, su, mu, cu⟩ := loadCtls_run g g10
  have rc : ∀ x ∈ rch n, x ∈ allX n := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mt _ (by decide)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact mt _ (by decide)
      · exact (List.mem_append.mp hx).elim (List.mem_append_right _) fun h => List.mem_append_left _ (List.mem_append_right _ h)
  obtain ⟨t, et, ht⟩ := hw u (sf.trans ((sg.imp (by decide) rc).trans (su.imp (by decide) mt))) (mu.trans (mg.trans mf)) cu
    (by rw [su.gpr _ (by decide), g3, f3]) fun j hj e he => by
      rw [← qc j hj e he, quadOf_congr (fun x hx => su.vec x (gregs_apart j (by omega) x hx).2) e, qg j hj e he, mf, f3]
      refine congrArg _ (quadOf_congr (fun x hx => (xf x).trans (se.vec x fun h => (gregs_word j (by omega) x hx).2.1 h)) e)
  exact WP.of_runBlock ⟨t, run_append eu et, ht⟩

end VG.Proof.Seed.PPC64LE
