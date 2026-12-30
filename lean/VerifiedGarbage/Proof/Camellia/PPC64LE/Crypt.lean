module

-- separate module: the proof of the block functions is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Proof.Camellia.PPC64LE.Keys
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.VBlocks.PPC64LE.Copy

/-!
# Camellia's cipher on PPC64LE's vector registers

`crypt_wp`: `cryptWith` (`Impl/Camellia/PPC64LE/Layers.lean`) around any code
that loads the pairs and stores them does the cipher's groups of rounds
(`groupsN`) on each block, with the subkeys in the order of the direction.
`crypt8_wp` and `crypt1_wp` are the cipher on the blocks in memory.
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.Camellia.PPC64LE
open VG.Impl.Aes.PPC64LE (shrI movR)
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE
open VG.Spec.Camellia (wordAt blockAt encodeBlock decodeBlock Direction)

/-! ## The subkeys' addresses -/

/-- The number of the subkey that comes `i`-th, but for the postwhitening's. -/
def kIdx : Direction → Nat → Nat → Nat
  | .encrypt, _, i => i
  | .decrypt, g, i => 8 * g + 1 - i

/-- The address of subkey `n` of the schedule `S`. -/
def kA (S : Addr) (n : Nat) : Addr := S + BitVec.ofNat 64 (8 * n)

/-- The step of the subkeys' pointer. -/
def stepW : Direction → BitVec 64
  | .encrypt => 8
  | .decrypt => -8

theorem kA_step (S : Addr) (d : Direction) {g i : Nat} (hi : i ≤ 8 * g) :
    kA S (kIdx d g i) + stepW d = kA S (kIdx d g (i + 1)) := by
  cases d
  · exact VG.Offset.add_add S (8 * i) 8
  · show S + BitVec.ofNat 64 (8 * (8 * g + 1 - i)) + -8 = S + BitVec.ofNat 64 (8 * (8 * g + 1 - (i + 1)))
    rw [show 8 * (8 * g + 1 - i) = 8 * (8 * g + 1 - (i + 1)) + 8 by omega, ← VG.Offset.add_add, BitVec.add_assoc]
    exact BitVec.add_zero _

/-- The subkeys in the order of the direction, read from memory `m`. -/
def keyE (d : Direction) (m : Mem) (S : Addr) (g i : Nat) : BitVec 64 := wordAt m (kA S (dirPerm d g i))

theorem dirPerm_mid {d : Direction} {g i : Nat} (h2 : 2 ≤ i) (h : i < 8 * g) : dirPerm d g i = kIdx d g i := by
  cases d
  · rfl
  · simp only [dirPerm, decPerm, kIdx, show ¬ i < 2 by omega, h, ite_true, ite_false]

/-- The schedule can be read. -/
def KeysOk (s : State) (S : Addr) (g : Nat) : Prop := ∀ n < 8 * g + 2, InRegions (s.rd ++ s.wr) (kA S n) 8

/-! ## The tables -/

theorem tval_ok : (TabOk (tblv tableWords 0) ctlA ∧ TabOk (tblv tableWords 1) ctlB) ∧ TabOk (tblv tableWords 2) lowW ∧
    TabOk (tblv tableWords 3) inLo ∧ TabOk (tblv tableWords 4) in4Lo ∧ TabOk (tblv tableWords 5) inHi ∧
    TabOk (tblv tableWords 6) in4Hi ∧ TabOk (tblv tableWords 7) outLo ∧ TabOk (tblv tableWords 8) out2Lo ∧
    TabOk (tblv tableWords 9) outHi ∧ TabOk (tblv tableWords 10) out2Hi ∧ TabOk (tblv tableWords 11) out3Lo ∧
    TabOk (tblv tableWords 12) out3Hi ∧ TabOk (tblv tableWords 13) nibF ∧ TabOk (tblv tableWords 14) selIn ∧
    TabOk (tblv tableWords 15) selOut ∧ TabOk (tblv tableWords 16) mask36 ∧ TabOk (tblv tableWords 17) permP := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro j hj; revert j; decide)

def ctlRegs' : List VSR := [.v .v3, .v .v4]

theorem loadCtls_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa loadCtls s = some t ∧ Same [.r11] ctlRegs' s t ∧ t.mem = s.mem ∧ BCtl t.readX := by
  obtain ⟨t, e, sm, m, v⟩ := loadTbls_run (ws := tableWords) [.v3, .v4] 0 s h10 (by decide) (by decide) (by decide)
  refine ⟨t, e, sm, m, ?_, ?_⟩
  · rw [v 0 _ rfl]; exact tval_ok.1.1
  · rw [v 1 _ rfl]; exact tval_ok.1.2

theorem loadConsts_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa loadConsts s = some t ∧ Same [.r11] (.v .v3 :: consts) s t ∧ t.mem = s.mem ∧ Regs t.readX := by
  obtain ⟨a, ea, sa, ma, v⟩ := loadTbls_run (ws := tableWords) cregs 2 s h10 (by decide) (by decide) (by decide)
  let b := a.writeX (.f .vs10) (a.readX (.v .v3))
  let c := b.writeX (.v .v4) (ofVWords fun _ => BitVec.ofInt 32 (-4))
  have keep : ∀ x, x ≠ .f .vs10 → x ≠ .v .v4 → c.readX x = a.readX x := fun x h7 h8 =>
    (readX_writeX_of_ne _ _ h8).trans (readX_writeX_of_ne _ _ h7)
  have k : ∀ {t : Vector Byte 16} (i : Nat) (r : VReg), cregs[i]? = some r → r ≠ .v4 → TabOk (tblv tableWords (2 + i)) t →
      TabOk (c.readX (.v r)) t := fun i r e h4 ht => by
    rw [keep _ (by simp) (by simpa using h4), v i r e]; exact ht
  obtain ⟨-, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := tval_ok
  refine ⟨c, run_append ea ?_, (sa.imp (fun _ h => h) (by decide)).trans (((Same.writeX a _ _).imp nil_sub (by decide)).trans
    ((Same.writeX b _ _).imp nil_sub (by decide))), ma, ?_, k 1 _ rfl (by decide) w1, k 2 _ rfl (by decide) w2,
    k 3 _ rfl (by decide) w3, k 4 _ rfl (by decide) w4, k 5 _ rfl (by decide) w5, k 6 _ rfl (by decide) w6,
    k 7 _ rfl (by decide) w7, k 8 _ rfl (by decide) w8, k 9 _ rfl (by decide) w9, k 10 _ rfl (by decide) w10,
    k 11 _ rfl (by decide) w11, k 12 _ rfl (by decide) w12, k 13 _ rfl (by decide) w13, k 14 _ rfl (by decide) w14,
    k 15 _ rfl (by decide) w15, ?_⟩
  · rw [runBlock_cons, exec_mov, runStep_some, runBlock_cons, exec_splatImm (by decide), runStep_some, runBlock_nil]
  · rw [readX_writeX_self]; exact count_splat (by decide)
  · rw [show c.readX (.f .vs10) = b.readX (.f .vs10) from readX_writeX_of_ne _ _ (by decide), readX_writeX_self, v 0 _ rfl]
    exact w0

/-! ## Six rounds -/

/-- `n` rounds, with the subkeys from `E i` on. -/
def rds (E : Nat → BitVec 64) (i : Nat) : Nat → BitVec 64 × BitVec 64 → BitVec 64 × BitVec 64
  | 0, d => d
  | n + 1, d => rnd (E (i + n)) (rds E i n d)

theorem rds6 (E : Nat → BitVec 64) (i : Nat) (d : BitVec 64 × BitVec 64) : rds E (2 + 8 * i) 6 d = pairsN E i 3 d := by
  have p : ∀ k k' d, rnd k' (rnd k d) = pair k k' d := fun _ _ _ => rfl
  simp only [rds, p, pairsN, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil, List.nil_append]
  simp only [show 2 + 8 * i + 2 * 0 = 2 + 8 * i + 0 by omega, show 3 + 8 * i + 2 * 0 = 2 + 8 * i + 1 by omega,
    show 2 + 8 * i + 2 * 1 = 2 + 8 * i + 2 by omega, show 3 + 8 * i + 2 * 1 = 2 + 8 * i + 3 by omega,
    show 2 + 8 * i + 2 * 2 = 2 + 8 * i + 4 by omega, show 3 + 8 * i + 2 * 2 = 2 + 8 * i + 5 by omega]

/-- The registers the groups of `n` pairs write. -/
def rgs : List Reg := [.r4, .r6, .r11, .r12]
def rch (n : Nat) : List VSR := .f .vs8 :: .f .vs9 :: (ps n ++ rtmps)

theorem rch_consts {n : Nat} (hn : n ≤ 4) : ∀ x ∈ consts, x ∉ rch n := fun x h hm => by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact absurd h (by decide)
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd h (by decide)
    · rcases List.mem_append.mp hm with hm | hm
      · exact (ps_word hn hm).1.2.1 h
      · exact (consts_tmps x h).1 hm

/-- What the groups keep, from `s` to `t`: subkey `i` was the last. -/
structure GInv (d : Direction) (g n : Nat) (S : Addr) (s : State) (i : Nat) (v : Nat → Nat → BitVec 64 × BitVec 64) (t : State) :
    Prop where
  same : Same rgs (rch n) s t
  mem : t.mem = s.mem
  regs : Regs t.readX
  r4 : t.gpr .r4 = kA S (kIdx d g i)
  val : ∀ j < n, ∀ e < 2, stOf t.readX j e = v j e

variable {d : Direction} {g n : Nat} {S : Addr} {s : State} {v : Nat → Nat → BitVec 64 × BitVec 64}

/-- The next subkey, to `x`. -/
theorem GInv.key {i : Nat} {t : State} (h : GInv d g n S s i v t) (hk : KeysOk s S g) (h9 : s.gpr .r9 = stepW d) (hn : n ≤ 4)
    (h1 : 1 ≤ i) (hi : i + 1 < 8 * g) {x : VSR} (hx : x ∈ kregs) :
    ∃ u, runBlock isa (nextKey x) t = some u ∧ GInv d g n S s (i + 1) v u ∧ Same [.r11, .r4] [x, .v .v0, .v .v1] t u ∧
      Dup (u.readX x) (keyE d s.mem S g (i + 1)) := by
  have a9 : t.gpr .r4 + t.gpr .r9 = kA S (kIdx d g (i + 1)) := by
    rw [h.r4, h.same.gpr _ (by decide), h9, kA_step S d (by omega)]
  have lt : kIdx d g (i + 1) < 8 * g + 2 := dirPerm_mid (d := d) (by omega : 2 ≤ i + 1) hi ▸ dirPerm_lt d (by omega)
  obtain ⟨u, eu, su, mu, u4, ku⟩ := nextKey_run (s := t) (by rw [a9, h.same.rd, h.same.wr]; exact hk _ lt) x
  have hx' : ∀ y ∈ [x, VSR.v .v0, .v .v1], y ∈ rch n := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · simp [kregs] at hx; rcases hx with rfl | rfl <;> simp [rch]
    · simp [rch, rtmps]
    · simp [rch, rtmps]
  have sep : ∀ y ∈ [x, VSR.v .v0, .v .v1], y ∈ kregs ∨ y ∈ rtmps := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact .inl hx
    · exact .inr (by decide)
    · exact .inr (by decide)
  refine ⟨u, eu, ⟨h.same.trans (su.imp (by decide) hx'), mu.trans h.mem, h.regs.congr fun y hy => su.vec y fun hm => ?_,
    u4.trans a9, fun j hj e he => (stOf_congr (fun y hy => su.vec y fun hm => ?_) e).trans (h.val j hj e he)⟩, su, ?_⟩
  · exact (sep y hm).elim (consts_tmps y hy).2 (consts_tmps y hy).1
  · have w := (pregs_word j (by omega) y hy).1
    exact (sep y hm).elim w.2.2 w.1
  · rw [a9, h.mem] at ku; rw [keyE, dirPerm_mid (by omega) hi]; exact ku

/-- Code on vector registers. -/
theorem GInv.vrun {i : Nat} {t : State} (h : GInv d g n S s i v t) (hn : n ≤ 4) {is : List Instr} {f : BitVec 64 × BitVec 64 → BitVec 64 × BitVec 64}
    {T : List VSR} (hT : ∀ x ∈ T, x ∈ rtmps)
    (r : VRun is t (ps n ++ T) fun u => ∀ j < n, ∀ e < 2, stOf u.readX j e = f (stOf t.readX j e)) :
    ∃ u, runBlock isa is t = some u ∧ GInv d g n S s i (fun j e => f (v j e)) u ∧ u.gpr = t.gpr := by
  obtain ⟨u, eu, su, mu, pu⟩ := r.same
  have sub : ∀ x ∈ ps n ++ T, x ∈ rch n := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp only [List.mem_append] at hx ⊢; exact hx.imp id (hT x)))
  refine ⟨u, eu, ⟨h.same.trans (su.imp nil_sub sub), mu.trans h.mem, h.regs.congr fun x hx => su.vec x fun hm =>
    rch_consts hn x hx (sub x hm), (su.gpr _ List.not_mem_nil).trans h.r4, fun j hj e he => by rw [pu j hj e he, h.val j hj e he]⟩,
    funext fun r => su.gpr r List.not_mem_nil⟩

theorem ne_zero_of {m : Nat} (h : 0 < m) (h' : m < 2 ^ 64) : (BitVec.ofNat 64 m == 0) = false :=
  beq_eq_false_iff_ne.mpr fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h'] at this
    simp at this; omega

/-- Writing a register none of `GInv`'s facts name. -/
theorem GInv.write {i : Nat} {t : State} (h : GInv d g n S s i v t) {r : Reg} (hr : r ∈ [Reg.r6, .r12]) (x : BitVec 64) :
    GInv d g n S s i v (t.write r x) :=
  ⟨h.same.trans ((Same.write t r x).imp (fun q hq => by rw [List.mem_singleton.mp hq]; exact (by decide : ∀ r ∈ [Reg.r6, .r12], r ∈ rgs) r hr) nil_sub),
    h.mem, h.regs.congr fun y _ => readX_write t r x y,
    (gpr_write_of_ne _ _ fun e => (by decide : ∀ r ∈ [Reg.r6, .r12], Reg.r4 ≠ r) r hr e).trans h.r4,
    fun j hj e he => (stOf_congr (fun y _ => readX_write t r x y) e).trans (h.val j hj e he)⟩

theorem rounds_wp (hk : KeysOk s S g) (h9 : s.gpr .r9 = stepW d) (hn : n ≤ 4) {i : Nat} (hi : i < g) {t : State}
    (h : GInv d g n S s (1 + 8 * i) v t) (h6 : t.gpr .r6 = BitVec.ofNat 64 6) {Q : State → Prop}
    (hQ : ∀ u, GInv d g n S s (7 + 8 * i) (fun j e => rds (keyE d s.mem S g) (2 + 8 * i) 6 (v j e)) u → u.gpr .r12 = t.gpr .r12 → Q u) :
    WP isa (.loop (.block (nextKey (.f .vs8) ++ rounds1 n ++ [.subi .r6 .r6 1])) (.nonzero .d .r6)) t Q := by
  refine WP.mono (WP.loop (M := isa) (Q := fun u => GInv d g n S s (7 + 8 * i) (fun j e => rds (keyE d s.mem S g) (2 + 8 * i) 6 (v j e)) u ∧
      u.gpr .r12 = t.gpr .r12) (fun m u => (1 ≤ m ∧ m ≤ 6) ∧ u.gpr .r6 = BitVec.ofNat 64 m ∧ u.gpr .r12 = t.gpr .r12 ∧
      GInv d g n S s (1 + 8 * i + (6 - m)) (fun j e => rds (keyE d s.mem S g) (2 + 8 * i) (6 - m) (v j e)) u)
    (fun m u inv => ?_) 6 t ⟨by decide, h6, rfl, h⟩) fun u hu => hQ u hu.1 hu.2
  obtain ⟨hm, u6, u12, gu⟩ := inv
  obtain ⟨a, ea, ga, sa, ka⟩ := gu.key hk h9 hn (by omega) (by omega) (x := .f .vs8) (by decide)
  obtain ⟨b, eb, gb, sb⟩ := ga.vrun hn (fun _ h => h) (rounds1_run ga.regs ka hn)
  let c := b.write .r6 (b.gpr .r6 - BitVec.ofNat 64 1)
  have gc := gb.write (r := .r6) (by decide) (b.gpr .r6 - BitVec.ofNat 64 1)
  have c6 : c.gpr .r6 = BitVec.ofNat 64 (m - 1) := by
    rw [gpr_write_self, sb, sa.gpr _ (by decide), u6, VG.Offset.ofNat_sub_ofNat (by omega)]
  have c12 : c.gpr .r12 = t.gpr .r12 := by rw [gpr_write_of_ne _ _ (by decide), sb, sa.gpr _ (by decide), u12]
  have gc' : GInv d g n S s (1 + 8 * i + (6 - (m - 1))) (fun j e => rds (keyE d s.mem S g) (2 + 8 * i) (6 - (m - 1)) (v j e)) c := by
    rw [show 6 - (m - 1) = 6 - m + 1 by omega]
    have q : (fun j e => rds (keyE d s.mem S g) (2 + 8 * i) (6 - m + 1) (v j e)) =
        fun j e => rnd (keyE d s.mem S g (1 + 8 * i + (6 - m) + 1)) (rds (keyE d s.mem S g) (2 + 8 * i) (6 - m) (v j e)) := by
      funext j e; rw [rds, show 2 + 8 * i + (6 - m) = 1 + 8 * i + (6 - m) + 1 by omega]
    rw [q]; exact gc
  refine WP.of_runBlock ⟨c, run_append (run_append ea eb) (by
    rw [runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]), ?_⟩
  have ev : isa.eval (.nonzero .d .r6) c = some !(BitVec.ofNat 64 (m - 1) == 0) := by rw [eval_nonzero_beq, c6]
  rcases (by omega : m = 1 ∨ 1 < m) with rfl | h1
  · exact .inl ⟨ev, (show 1 + 8 * i + (6 - (1 - 1)) = 7 + 8 * i by omega) ▸ gc', c12⟩
  · exact .inr ⟨ev.trans (by rw [ne_zero_of (by omega) (by omega)]; rfl), m - 1, by omega, by omega, c6, c12, gc'⟩

/-! ## The groups -/

theorem groups_wp (hk : KeysOk s S g) (h9 : s.gpr .r9 = stepW d) (hn : n ≤ 4) (hg : 1 ≤ g ∧ g ≤ 4)
    (h : GInv d g n S s 1 v s) (h12 : s.gpr .r12 = BitVec.ofNat 64 (64 * g)) :
    WP isa (.loop (Impl.Camellia.PPC64LE.group n) (.nonzero .d .r12)) s
      (GInv d g n S s (8 * g - 1) fun j e => groupsN g (keyE d s.mem S g) g (v j e)) := by
  refine WP.loop (M := isa) (fun m u => (1 ≤ m ∧ m ≤ g) ∧ u.gpr .r12 = BitVec.ofNat 64 (64 * m) ∧
    GInv d g n S s (1 + 8 * (g - m)) (fun j e => groupsN g (keyE d s.mem S g) (g - m) (v j e)) u) (fun m u inv => ?_) g s
    ⟨by omega, h12, by rw [Nat.sub_self]; exact h⟩
  obtain ⟨hm, u12, gu⟩ := inv
  have ga := gu.write (r := .r6) (by decide) (BitVec.ofNat 64 6)
  refine WP.seq (WP.of_runBlock ⟨u.write .r6 (BitVec.ofNat 64 6), by rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil],
    WP.seq (rounds_wp hk h9 hn (i := g - m) (by omega) ga (gpr_write_self _ _ _) fun b gb b12 => ?_)⟩)
  let c := b.write .r12 (b.gpr .r12 - BitVec.ofNat 64 64)
  have c12 : c.gpr .r12 = BitVec.ofNat 64 (64 * (m - 1)) := by
    rw [gpr_write_self, b12, gpr_write_of_ne _ _ (by decide), u12, VG.Offset.ofNat_sub_ofNat (by omega), show 64 * m - 64 = 64 * (m - 1) by omega]
  have gc := gb.write (r := .r12) (by decide) (b.gpr .r12 - BitVec.ofNat 64 64)
  have gn : ∀ x, groupsN g (keyE d s.mem S g) (g - m + 1) x = if m = 1 then rds (keyE d s.mem S g) (2 + 8 * (g - m)) 6 (groupsN g (keyE d s.mem S g) (g - m) x)
      else flP (keyE d s.mem S g (8 + 8 * (g - m))) (keyE d s.mem S g (9 + 8 * (g - m)))
        (rds (keyE d s.mem S g) (2 + 8 * (g - m)) 6 (groupsN g (keyE d s.mem S g) (g - m) x)) := fun x => by
    rw [groupsN_succ, group_eq, ← rds6]
    by_cases h : m = 1
    · rw [ite_eq_right (by omega), ite_eq_left h]
    · rw [ite_eq_left (by omega), ite_eq_right h]; rfl
  refine WP.seq (WP.of_runBlock ⟨c, by rw [runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil], ?_⟩)
  have ev : ∀ w : State, w.gpr .r12 = BitVec.ofNat 64 (64 * (m - 1)) → isa.eval (.nonzero .d .r12) w = some !(BitVec.ofNat 64 (64 * (m - 1)) == 0) := fun w hw => by
    rw [eval_nonzero_beq, hw]
  rcases (by omega : m = 1 ∨ 1 < m) with rfl | h1
  · refine WP.ite false (ev c c12) (fun h => nomatch h) fun _ => WP.of_runBlock ⟨c, runBlock_nil .., .inl ⟨ev c c12, ?_⟩⟩
    simp only [ite_true, show g - 1 + 1 = g by omega] at gn
    have q := gc
    rw [show 7 + 8 * (g - 1) = 8 * g - 1 by omega] at q
    exact ⟨q.same, q.mem, q.regs, q.r4, fun j hj e he => (q.val j hj e he).trans (gn _).symm⟩
  · have nz : (BitVec.ofNat 64 (64 * (m - 1)) == 0) = false := ne_zero_of (by omega) (by omega)
    obtain ⟨p, ep, gp, sp, kp⟩ := gc.key hk h9 hn (by omega) (by omega) (x := .f .vs8) (by decide)
    obtain ⟨q, eq, gq, sq, kq⟩ := gp.key hk h9 hn (by omega) (by omega) (x := .f .vs9) (by decide)
    let r := q.writeX (.v .v3) (ofVWords fun _ => BitVec.ofInt 32 1)
    have sr := Same.writeX q (.v .v3) (ofVWords fun _ => BitVec.ofInt 32 1)
    have gr : GInv d g n S s (7 + 8 * (g - m) + 1 + 1) (fun j e => rds (keyE d s.mem S g) (2 + 8 * (g - m)) 6 (groupsN g (keyE d s.mem S g) (g - m) (v j e))) r :=
      ⟨gq.same.trans (sr.imp nil_sub (by simp [rch, rtmps])), (OnlyX.writeX q _ _).mem.trans gq.mem,
        gq.regs.congr fun x hx => sr.vec x fun hm => (consts_tmps x hx).1 (List.mem_singleton.mp hm ▸ by decide),
        (sr.gpr _ List.not_mem_nil).trans gq.r4, fun j hj e he => (stOf_congr (fun x hx => sr.vec x fun hm =>
          (pregs_word j (by omega) x hx).1.1 (List.mem_singleton.mp hm ▸ by decide)) e).trans (gq.val j hj e he)⟩
    have r8 : Dup (r.readX (.f .vs8)) (keyE d s.mem S g (8 + 8 * (g - m))) := by
      rw [sr.vec _ (by decide), sq.vec _ (by decide), show 8 + 8 * (g - m) = 7 + 8 * (g - m) + 1 by omega]; exact kp
    have r9 : Dup (r.readX (.f .vs9)) (keyE d s.mem S g (9 + 8 * (g - m))) := by
      rw [sr.vec _ (by decide), show 9 + 8 * (g - m) = 7 + 8 * (g - m) + 1 + 1 by omega]; exact kq
    obtain ⟨w, ew, gw, sw⟩ := gr.vrun hn (by decide) (flPairs_run gr.regs (by rw [readX_writeX_self]; exact count_splat (by decide)) r8 r9 hn)
    have w12 : w.gpr .r12 = BitVec.ofNat 64 (64 * (m - 1)) := by
      rw [sw, sr.gpr _ List.not_mem_nil, sq.gpr _ (by decide), sp.gpr _ (by decide), c12]
    refine WP.ite true ((ev c c12).trans (by rw [nz]; rfl)) (fun _ => WP.of_runBlock ⟨w, ?_, .inr ⟨(ev w w12).trans (by rw [nz]; rfl), m - 1, by omega, by omega, w12, ?_⟩⟩) fun h => nomatch h
    · refine run_append (run_append (run_append ep eq) ?_) ew
      rw [runBlock_cons, exec_splatImm (by decide), runStep_some, runBlock_nil]
    · have e1 : g - (m - 1) = g - m + 1 := by omega
      rw [e1, show 1 + 8 * (g - m + 1) = 7 + 8 * (g - m) + 1 + 1 by omega]
      refine ⟨gw.same, gw.mem, gw.regs, gw.r4, fun j hj e he => (gw.val j hj e he).trans ?_⟩
      rw [gn, ite_eq_right (by omega)]

/-! ## The setup -/

theorem dirPerm_ends (d : Direction) (g : Nat) : dirPerm d g 1 = dirPerm d g 0 + 1 ∧ dirPerm d g (8 * g + 1) = dirPerm d g (8 * g) + 1 := by
  cases d
  · exact ⟨rfl, rfl⟩
  · simp only [dirPerm, decPerm]; constructor <;> (repeat' split) <;> omega

theorem kA_succ (S : Addr) (n : Nat) : kA S n + 8 = kA S (n + 1) := VG.Offset.add_add S (8 * n) 8

/-- What `setup` leaves. -/
structure Ready (d : Direction) (g : Nat) (S : Addr) (t : State) : Prop where
  tbl : t.gpr .r10 = t.syms tableSym
  r12 : t.gpr .r12 = BitVec.ofNat 64 (64 * g)
  pre : t.gpr .r7 = kA S (dirPerm d g 0)
  post : t.gpr .r8 = kA S (dirPerm d g (8 * g))
  r4 : t.gpr .r4 = kA S (kIdx d g 1)
  r9 : t.gpr .r9 = stepW d

def setupGs : List Reg := [.r0, .r4, .r7, .r8, .r9, .r10, .r12]

theorem setup_wp {R : Nat} (hR : R = 18 ∨ R = 24) (s : State) (h3 : s.gpr .r3 = S) (h28 : s.gpr .r28 = BitVec.ofNat 64 R)
    (h4 : s.gpr .r4 = BitVec.ofNat 64 (dirBit d)) :
    WP isa setup s fun t => Same setupGs [] s t ∧ t.mem = s.mem ∧ Ready d (R / 6) S t := by
  obtain ⟨a, ea, sa, ma, a10⟩ := symAddr_run s (save := .r0) (d := .r10) (by decide) (by decide) tableSym
  let b := a.write .r12 (a.gpr .r28 >>> 3)
  let c := b.write .r12 (b.gpr .r12 + BitVec.ofNat 64 1)
  let e := c.write .r12 (c.gpr .r12 <<< 6)
  have se : Same setupGs [] s e := (sa.imp (by decide) nil_sub).trans (((Same.write a _ _).imp (by decide) nil_sub).trans
    (((Same.write b _ _).imp (by decide) nil_sub).trans ((Same.write c _ _).imp (by decide) nil_sub)))
  have e12 : e.gpr .r12 = BitVec.ofNat 64 (64 * (R / 6)) := by
    rw [gpr_write_self, gpr_write_self, gpr_write_self, sa.gpr _ (by decide), h28]
    rcases hR with rfl | rfl <;> decide
  have ek : ∀ r, r ≠ .r12 → e.gpr r = a.gpr r := fun r hr => by
    rw [gpr_write_of_ne _ _ hr, gpr_write_of_ne _ _ hr, gpr_write_of_ne _ _ hr]
  have e3 : e.gpr .r3 = S := (se.gpr _ (by decide)).trans h3
  have e4 : e.gpr .r4 = BitVec.ofNat 64 (dirBit d) := by rw [ek _ (by decide), sa.gpr _ (by decide), h4]
  have e10 : e.gpr .r10 = e.syms tableSym := (ek _ (by decide)).trans a10
  refine WP.seq (WP.of_runBlock ⟨e, run_append ea (by
    rw [runBlock_cons, shrI, exec_lsr_d (by decide), runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some,
      runBlock_cons, exec_lsl (by decide), runStep_some, runBlock_nil]), ?_⟩)
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 (8 * 0) = x := fun x => BitVec.add_zero x
  have ev : isa.eval (.zero .d .r4) e = some (BitVec.ofNat 64 (dirBit d) == 0) := by rw [eval_zero, e4]
  cases d
  · refine WP.ite true ev (fun _ => ?_) fun h => nomatch h
    let f := e.write .r7 (e.gpr .r3 ||| e.gpr .r3)
    let g := f.write .r8 (f.gpr .r3 + f.gpr .r12)
    let h := g.write .r4 (g.gpr .r3 + BitVec.ofNat 64 8)
    let i := h.write .r9 (BitVec.ofNat 64 8)
    refine WP.of_runBlock ⟨i, by
      rw [runBlock_cons, movR, exec_logic, runStep_some, runBlock_cons, exec_add, runStep_some, runBlock_cons,
        exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil],
      se.trans (((Same.write e _ _).imp (by decide) nil_sub).trans (((Same.write f _ _).imp (by decide) nil_sub).trans
        (((Same.write g _ _).imp (by decide) nil_sub).trans ((Same.write h _ _).imp (by decide) nil_sub)))), ma, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact e10
    · exact e12
    · show e.gpr .r3 ||| e.gpr .r3 = _
      rw [BitVec.or_self, e3]; exact (z S).symm
    · show e.gpr .r3 + e.gpr .r12 = _
      rw [e3, e12, kA, show dirPerm .encrypt (R / 6) (8 * (R / 6)) = 8 * (R / 6) from rfl, show 64 * (R / 6) = 8 * (8 * (R / 6)) by omega]
    · show e.gpr .r3 + BitVec.ofNat 64 8 = _
      rw [e3]; rfl
    · rfl
  · refine WP.ite false ev (fun h => nomatch h) fun _ => ?_
    let f := e.write .r7 (e.gpr .r3 + e.gpr .r12)
    let g := f.write .r8 (f.gpr .r3 ||| f.gpr .r3)
    let h := g.write .r4 (g.gpr .r7 ||| g.gpr .r7)
    let i := h.write .r9 (BitVec.ofNat 64 0)
    let j := i.write .r9 (i.gpr .r9 - BitVec.ofNat 64 8)
    refine WP.of_runBlock ⟨j, by
      rw [runBlock_cons, exec_add, runStep_some, runBlock_cons, movR, exec_logic, runStep_some, runBlock_cons, movR, exec_logic, runStep_some,
        runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil],
      se.trans (((Same.write e _ _).imp (by decide) nil_sub).trans (((Same.write f _ _).imp (by decide) nil_sub).trans
        (((Same.write g _ _).imp (by decide) nil_sub).trans (((Same.write h _ _).imp (by decide) nil_sub).trans
          ((Same.write i _ _).imp (by decide) nil_sub))))), ma, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact e10
    · exact e12
    · show e.gpr .r3 + e.gpr .r12 = _
      rw [e3, e12, kA, show dirPerm .decrypt (R / 6) 0 = 8 * (R / 6) from rfl, show 64 * (R / 6) = 8 * (8 * (R / 6)) by omega]
    · show e.gpr .r3 ||| e.gpr .r3 = _
      rw [BitVec.or_self, e3, show dirPerm .decrypt (R / 6) (8 * (R / 6)) = 0 by
        simp only [dirPerm, decPerm, show ¬ 8 * (R / 6) < 2 by omega, Nat.lt_irrefl, ite_false, Nat.sub_self]]
      exact (z S).symm
    · show (e.gpr .r3 + e.gpr .r12) ||| (e.gpr .r3 + e.gpr .r12) = _
      rw [BitVec.or_self, e3, e12, kA, show kIdx .decrypt (R / 6) 1 = 8 * (R / 6) from rfl, show 64 * (R / 6) = 8 * (8 * (R / 6)) by omega]
    · show BitVec.ofNat 64 0 - BitVec.ofNat 64 8 = _
      decide

/-! ## The cipher -/

/-- The registers the cipher writes. -/
def cgs : List Reg := [.r0, .r4, .r6, .r7, .r8, .r9, .r10, .r11, .r12]
def allX : List VSR := .f .vs8 :: .f .vs9 :: .v .v0 :: .v .v1 :: .v .v2 :: .v .v3 :: (consts ++ ps 4)

theorem ps_all {n : Nat} (hn : n ≤ 4) : ∀ x ∈ ps n, x ∈ allX := fun x hx => by
  obtain ⟨j, hj, hx⟩ := ps_mem hx
  have := mem_ps (show j < 4 by omega) hx
  simp [allX, this]

theorem consts_all : ∀ x ∈ .v .v3 :: consts, x ∈ allX := by decide

theorem rch_all {n : Nat} (hn : n ≤ 4) : ∀ x ∈ rch n, x ∈ allX := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · decide
  · rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact (List.mem_append.mp hx).elim (ps_all hn x) ((by decide : ∀ x ∈ rtmps, x ∈ allX) x)

theorem crypt_wp {R : Nat} (hR : R = 18 ∨ R = 24) (hn : n ≤ 4) (h3 : s.gpr .r3 = S) (h28 : s.gpr .r28 = BitVec.ofNat 64 R)
    (h4 : s.gpr .r4 = BitVec.ofNat 64 (dirBit d)) (hk : KeysOk s S (R / 6)) {load store : List Instr} {Q : State → Prop}
    (hl : ∀ a, Same cgs allX s a → a.mem = s.mem → BCtl a.readX → Dup (a.readX (.f .vs8)) (keyE d s.mem S (R / 6) 0) →
      Dup (a.readX (.f .vs9)) (keyE d s.mem S (R / 6) 1) → ∃ b, runBlock isa load a = some b ∧
        Same [.r11] (ps n ++ ltmps) a b ∧ b.mem = a.mem ∧ ∀ j < n, ∀ e < 2, stOf b.readX j e = v j e)
    (hw : ∀ c, Same cgs allX s c → c.mem = s.mem → BCtl c.readX → Dup (c.readX (.f .vs8)) (keyE d s.mem S (R / 6) (8 * (R / 6))) →
      Dup (c.readX (.f .vs9)) (keyE d s.mem S (R / 6) (8 * (R / 6) + 1)) →
      (∀ j < n, ∀ e < 2, stOf c.readX j e = groupsN (R / 6) (keyE d s.mem S (R / 6)) (R / 6) (v j e)) →
      ∃ t, runBlock isa store c = some t ∧ Q t) :
    WP isa (cryptWith n load store) s Q := by
  have g1 : 1 ≤ R / 6 ∧ R / 6 ≤ 4 := by omega
  have lt0 := dirPerm_lt d (g := R / 6) (i := 0) (by omega)
  have lt1 := dirPerm_lt d (g := R / 6) (i := 1) (by omega)
  have lt2 := dirPerm_lt d (g := R / 6) (i := 8 * (R / 6)) (by omega)
  have lt3 := dirPerm_lt d (g := R / 6) (i := 8 * (R / 6) + 1) (by omega)
  obtain ⟨p1, p2⟩ := dirPerm_ends d (R / 6)
  refine WP.seq (WP.mono (setup_wp hR s h3 h28 h4) fun a ⟨sa, ma, ra⟩ => ?_)
  obtain ⟨b, eb, sb, mb, b8, b9⟩ := whiteKeys_run (s := a) (p := .r7) (by decide)
    (by rw [ra.pre, sa.rd, sa.wr]; exact hk _ lt0) (by rw [ra.pre, sa.rd, sa.wr, kA_succ, ← p1]; exact hk _ lt1)
  rw [ra.pre, ma] at b8 b9
  rw [kA_succ, ← p1] at b9
  have b10 : b.gpr .r10 = b.syms tableSym := (sb.gpr _ (by decide)).trans (ra.tbl.trans (congrFun sb.syms.symm _))
  obtain ⟨c, ec, sc, mc, cc⟩ := loadCtls_run b b10
  have tc : Same cgs allX s c := (sa.imp (by decide) nil_sub).trans ((sb.imp (by decide) (by decide)).trans (sc.imp (by decide) (by decide)))
  have mmc : c.mem = s.mem := mc.trans (mb.trans ma)
  obtain ⟨e, ee, se, me, ve⟩ := hl c tc mmc cc (by rw [sc.vec _ (by decide)]; exact b8) (by rw [sc.vec _ (by decide)]; exact b9)
  have e10 : e.gpr .r10 = e.syms tableSym := by
    rw [se.gpr _ (by decide), sc.gpr _ (by decide), b10, se.syms, sc.syms]
  obtain ⟨f, ef, sf, mf, rf⟩ := loadConsts_run e e10
  have te : Same cgs allX s f := tc.trans ((se.imp (by decide) fun x hx => (List.mem_append.mp hx).elim (ps_all hn x)
    ((by decide : ∀ x ∈ ltmps, x ∈ allX) x)).trans (sf.imp (by decide) consts_all))
  have mmf : f.mem = s.mem := mf.trans (me.trans mmc)
  have kf : ∀ r, r ∉ [Reg.r6, .r11] → f.gpr r = a.gpr r := fun r hr => by
    have h11 : r ∉ [Reg.r11] := fun h => hr (by rw [List.mem_singleton.mp h]; decide)
    rw [sf.gpr _ h11, se.gpr _ h11, sc.gpr _ h11, sb.gpr _ hr]
  have vf : ∀ j < n, ∀ e' < 2, stOf f.readX j e' = v j e' := fun j hj e' he =>
    (stOf_congr (fun x hx => sf.vec x fun hm => by
      have w := (pregs_word j (by omega) x hx).1
      rcases List.mem_cons.mp hm with rfl | hm
      · exact w.1 (by decide)
      · exact w.2.1 hm) e').trans (ve j hj e' he)
  refine WP.seq (WP.of_runBlock ⟨f, run_append (run_append (run_append eb ec) ee) ef, WP.seq (WP.mono (groups_wp (d := d) (g := R / 6) (S := S) (v := v)
    (s := f) (fun i hi => by rw [te.rd, te.wr]; exact hk i hi) (by rw [kf _ (by decide)]; exact ra.r9) hn g1
    ⟨.refl _ _ _, rfl, rf, by rw [kf _ (by decide)]; exact ra.r4, vf⟩ (by rw [kf _ (by decide)]; exact ra.r12)) fun h gh => ?_)⟩)
  have th : Same cgs allX s h := te.trans (gh.same.imp (by decide) (rch_all hn))
  have mmh : h.mem = s.mem := gh.mem.trans mmf
  have h8 : h.gpr .r8 = kA S (dirPerm d (R / 6) (8 * (R / 6))) := by rw [gh.same.gpr _ (by decide), kf _ (by decide)]; exact ra.post
  obtain ⟨p, ep, sp, mp, p8, p9⟩ := whiteKeys_run (s := h) (p := .r8) (by decide)
    (by rw [h8, th.rd, th.wr]; exact hk _ lt2) (by rw [h8, th.rd, th.wr, kA_succ, ← p2]; exact hk _ lt3)
  rw [h8, mmh] at p8 p9
  rw [kA_succ, ← p2] at p9
  have p10 : p.gpr .r10 = p.syms tableSym := by
    rw [sp.gpr _ (by decide), gh.same.gpr _ (by decide), sf.gpr _ (by decide), e10, sp.syms, gh.same.syms, sf.syms]
  obtain ⟨q, eq, sq, mq, cq⟩ := loadCtls_run p p10
  obtain ⟨t, et, ht⟩ := hw q (th.trans ((sp.imp (by decide) (by decide)).trans (sq.imp (by decide) (by decide))))
    (mq.trans (mp.trans mmh)) cq (by rw [sq.vec _ (by decide)]; exact p8) (by rw [sq.vec _ (by decide)]; exact p9) fun j hj e' he => by
      rw [← mmf, ← gh.val j hj e' he]
      refine stOf_congr (fun x hx => (sq.vec x fun hm => ?_).trans (sp.vec x fun hm => ?_)) e'
      · exact (pregs_word j (by omega) x hx).1.1 ((by decide : ∀ x ∈ ctlRegs', x ∈ rtmps ∨ x ∈ consts) x hm |>.elim id
          fun h => absurd h (pregs_word j (by omega) x hx).1.2.1)
      · have w := (pregs_word j (by omega) x hx).1
        exact ((by decide : ∀ x ∈ [VSR.f .vs8, .f .vs9, .v .v0, .v .v1], x ∈ kregs ∨ x ∈ rtmps) x hm).elim w.2.2 w.1
  exact WP.of_runBlock ⟨t, run_append (run_append ep eq) et, ht⟩

/-! ## The blocks in memory -/

theorem group_congr_words {R : Nat} (hR : R = 18 ∨ R = 24) (d : Direction) (m : Mem) (S : Addr) (b : Spec.Camellia.Block) :
    encodeBlock (cryptWords (R / 6) (keyE d m S (R / 6)) (decodeBlock b)) = blockFn (Spec.Camellia.subkeysAt m S R) d b := by
  have e : cryptWords (R / 6) (keyE d m S (R / 6)) (decodeBlock b) =
      cryptWords (R / 6) (fun i => (schedWords m S R).getD (dirPerm d (R / 6) i) 0) (decodeBlock b) :=
    Serial.cryptWords_congr _ (by rcases hR with rfl | rfl <;> simp) _ _ _ fun i hi =>
      (schedWords_getD m S (R := R) (dirPerm_lt d hi)).symm
  rw [e]
  cases d
  · simp only [blockFn, Spec.Camellia.encryptBlock, Spec.Camellia.subkeysAt, encryptWith_eq hR, dirPerm, schedWords]
  · simp only [blockFn, Spec.Camellia.decryptBlock, Spec.Camellia.subkeysAt, decryptWith_eq hR, dirPerm, schedWords]

/-- What the pairs hold after the prewhitening of the blocks `p j e` of memory `m`. -/
def preV (d : Direction) (m : Mem) (S : Addr) (g : Nat) (p : Addr) : BitVec 64 × BitVec 64 :=
  (wordAt m p ^^^ keyE d m S g 0, wordAt m (p + BitVec.ofNat 64 8) ^^^ keyE d m S g 1)

theorem block_done {R : Nat} (hR : R = 18 ∨ R = 24) (d : Direction) (m : Mem) (S p : Addr) {x : BitVec 64 × BitVec 64}
    (hx : x = groupsN (R / 6) (keyE d m S (R / 6)) (R / 6) (preV d m S (R / 6) p)) :
    encodeBlock ((x.2 ^^^ keyE d m S (R / 6) (8 * (R / 6))) ++ (x.1 ^^^ keyE d m S (R / 6) (8 * (R / 6) + 1))) =
      blockFn (Spec.Camellia.subkeysAt m S R) d (blockAt m p) := by
  rw [← group_congr_words hR]
  obtain ⟨a, b⟩ := decode_words m p
  simp only [cryptWords, a, b, hx]
  rfl

/-- The postwhitening of pair `j`. -/
theorem whiten_run {s : State} {j : Nat} (hj : j < 4) {k k' : BitVec 64} (hk : Dup (s.readX (.f .vs8)) k) (hk' : Dup (s.readX (.f .vs9)) k') :
    VRun (whitenPair j) s ltmps fun t => ∀ e < 2, half (t.readX (.v .v0)) e = (stOf s.readX j e).2 ^^^ k ∧
      half (t.readX (.v .v1)) e = (stOf s.readX j e).1 ^^^ k' := by
  have w0 := (pregs_word j hj (xr (2 * j)) (by simp [pregs])).2
  refine .one exec_xor (by decide) (.one exec_xor (by decide) (.nil fun e he => ?_))
  simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, w0, half_xor, hk e he, hk' e he, stOf, and_self]

theorem loadPairs_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {s : State} (h : BCtl s.readX) {k k' : BitVec 64}
    (hk : Dup (s.readX (.f .vs8)) k) (hk' : Dup (s.readX (.f .vs9)) k') : ∀ n ≤ 4,
    (∀ i < 2 * n, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (16 * i)) 16) →
    ∃ t, runBlock isa ((List.range n).flatMap fun j => loadPair base (32 * j) (32 * j + 16) j) s = some t ∧
      Same [.r11] (ps n ++ ltmps) s t ∧ t.mem = s.mem ∧ ∀ j < n, ∀ e < 2, stOf t.readX j e =
        (wordAt s.mem (s.gpr base + BitVec.ofNat 64 (16 * (2 * j + e))) ^^^ k,
          wordAt s.mem (s.gpr base + BitVec.ofNat 64 (16 * (2 * j + e)) + BitVec.ofNat 64 8) ^^^ k') := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨s, rfl, .refl _ _ s, rfl, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn hr
    obtain ⟨a, ea, sa, ma, va⟩ := ih (by omega) fun i hi => hr i (by omega)
    have kn : ∀ y ∈ [VSR.v .v3, .v .v4, .f .vs8, .f .vs9], a.readX y = s.readX y := fun y hy => sa.vec y fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact (show ∀ y ∈ [VSR.v .v3, .v .v4, .f .vs8, .f .vs9], ¬ Word y by decide) y hy (ps_word (by omega) hm).1
      · exact (show ∀ y ∈ [VSR.v .v3, .v .v4, .f .vs8, .f .vs9], y ∉ ltmps by decide) y hy hm
    have ab : a.gpr base = s.gpr base := sa.gpr _ (by simpa using hb.2)
    obtain ⟨b, eb, sb, mb, vb⟩ := loadPair_run hb (o := 32 * n) (o' := 32 * n + 16) (j := n) (by omega) (by omega) (by omega) (s := a)
      ⟨by rw [kn _ (by decide)]; exact h.a, by rw [kn _ (by decide)]; exact h.b⟩ (by rw [kn _ (by decide)]; exact hk)
      (by rw [kn _ (by decide)]; exact hk')
      (by rw [ab, sa.rd, sa.wr, show 32 * n = 16 * (2 * n) by omega]; exact hr _ (by omega))
      (by rw [ab, sa.rd, sa.wr, show 32 * n + 16 = 16 * (2 * n + 1) by omega]; exact hr _ (by omega))
    refine ⟨b, ?_, (sa.imp (fun _ h => h) fun x hx => ?_).trans (sb.imp (fun _ h => h) fun x hx => ?_), mb.trans ma, fun j hj e he => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea eb
    · rw [ps_succ]; simp only [List.mem_append] at hx ⊢; exact hx.elim (fun h => .inl (.inl h)) .inr
    · rw [ps_succ]; simp only [List.mem_append] at hx ⊢; exact hx.elim (fun h => .inl (.inr h)) .inr
    · by_cases e' : j = n
      · subst e'
        rw [vb e he, ab, ma]
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
        · rw [ite_eq_left rfl, show 32 * j = 16 * (2 * j + 0) by omega]
        · rw [ite_eq_right (by decide), show 32 * j + 16 = 16 * (2 * j + 1) by omega]
      · rw [← va j (by omega) e he]
        refine stOf_congr (fun x hx => sb.vec x fun hm => ?_) e
        rcases List.mem_append.mp hm with hm | hm
        · exact (pregs_sep j (by omega) n (by omega)).resolve_left e' x hx hm
        · exact (pregs_word j (by omega) x hx).1.1 ((by decide : ∀ x ∈ ltmps, x ∈ rtmps) x hm)

theorem blockAt_frame {m m' : Mem} {b : Addr} {o o' l : Nat} (f : Frame [⟨b + BitVec.ofNat 64 o, l⟩] m m')
    (h : o' + 16 ≤ o ∨ o + l ≤ o') (ho : o + l < 2 ^ 64) (ho' : o' + 16 < 2 ^ 64) :
    blockAt m' (b + BitVec.ofNat 64 o') = blockAt m (b + BitVec.ofNat 64 o') := by
  apply Vector.ext; intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  exact f.bytes (R := ⟨b + BitVec.ofNat 64 o', 16⟩) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (by omega) (by omega) (by omega)) (by show (16 : Nat) ≤ 2 ^ 64; decide) hi

/-- The block of halves `x`, with the postwhitening. -/
def outB (k k' : BitVec 64) (x : BitVec 64 × BitVec 64) : Spec.Camellia.Block := encodeBlock ((x.2 ^^^ k) ++ (x.1 ^^^ k'))

theorem ltmps_ctl : ∀ x ∈ [VSR.v .v3, .v .v4, .f .vs8, .f .vs9], x ∉ ltmps := by decide

/-- Block `e` of a pair that is whitened. -/
theorem storeHalf_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {o e : Nat} (he : e < 2) (ho : o < 2 ^ 15) {s : State}
    (h : BCtl s.readX) (hw : InRegions s.wr (s.gpr base + BitVec.ofNat 64 o) 16) {k k' : BitVec 64} {x : Nat → BitVec 64 × BitVec 64}
    (hx : ∀ e < 2, half (s.readX (.v .v0)) e = (x e).2 ^^^ k ∧ half (s.readX (.v .v1)) e = (x e).1 ^^^ k') :
    ∃ t, runBlock isa (storeOne base o (cOf e)) s = some t ∧ Same [.r11] ltmps s t ∧
      (∀ e < 2, half (t.readX (.v .v0)) e = (x e).2 ^^^ k ∧ half (t.readX (.v .v1)) e = (x e).1 ^^^ k') ∧
      Frame [⟨s.gpr base + BitVec.ofNat 64 o, 16⟩] s.mem t.mem ∧
      blockAt t.mem (s.gpr base + BitVec.ofNat 64 o) = outB k k' (x e) := by
  obtain ⟨t, et, st, t0, t1, ft, bt⟩ := storeOne_run hb he ho h hw
  exact ⟨t, et, st, fun e he => by rw [t0, t1]; exact hx e he, ft, by rw [bt, (hx e he).1, (hx e he).2]; rfl⟩

theorem BCtl.keep {s t : State} (h : BCtl s.readX) (st : Same [.r11] ltmps s t) : BCtl t.readX :=
  ⟨by rw [st.vec _ (by decide)]; exact h.a, by rw [st.vec _ (by decide)]; exact h.b⟩

theorem storePairs_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {s : State} (h : BCtl s.readX) {k k' : BitVec 64}
    (hk : Dup (s.readX (.f .vs8)) k) (hk' : Dup (s.readX (.f .vs9)) k') : ∀ n ≤ 4,
    (∀ i < 2 * n, InRegions s.wr (s.gpr base + BitVec.ofNat 64 (16 * i)) 16) →
    ∃ t, runBlock isa ((List.range n).flatMap fun j => whitenPair j ++ storeOne base (32 * j) .v3 ++ storeOne base (32 * j + 16) .v4) s = some t ∧
      Same [.r11] ltmps s t ∧ Frame [⟨s.gpr base, 32 * n⟩] s.mem t.mem ∧ ∀ j < n, ∀ e < 2,
        blockAt t.mem (s.gpr base + BitVec.ofNat 64 (16 * (2 * j + e))) = outB k k' (stOf s.readX j e) := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn hr
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega) fun i hi => hr i (by omega)
    obtain ⟨b, eb, sb, mb, vb⟩ := (whiten_run (s := a) (j := n) (by omega) (by rw [sa.vec _ (by decide)]; exact hk)
      (by rw [sa.vec _ (by decide)]; exact hk')).same
    have tb := sa.trans (sb.imp nil_sub fun _ h => h)
    have bb : b.gpr base = s.gpr base := tb.gpr _ (by simpa using hb.2)
    obtain ⟨c, ec, sc, vc, fc, bc⟩ := storeHalf_run hb (o := 16 * (2 * n + 0)) (e := 0) (by decide) (by omega) (h.keep tb)
      (by rw [bb, tb.wr]; exact hr _ (by omega)) vb
    have tc := tb.trans sc
    have cb : c.gpr base = s.gpr base := tc.gpr _ (by simpa using hb.2)
    obtain ⟨d, ed, sd, -, fd, bd⟩ := storeHalf_run hb (o := 16 * (2 * n + 1)) (e := 1) (by decide) (by omega) (h.keep tc)
      (by rw [cb, tc.wr]; exact hr _ (by omega)) vc
    rw [bb] at fc bc
    rw [cb] at fd bd
    rw [mb] at fc
    have vs : ∀ j < 4, ∀ e, stOf a.readX j e = stOf s.readX j e := fun j hj e => stOf_congr (fun x hx => sa.vec x fun hm =>
      (pregs_word j hj x hx).1.1 ((by decide : ∀ x ∈ ltmps, x ∈ rtmps) x hm)) e
    refine ⟨d, ?_, tc.trans sd, ?_, fun j hj e he => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine run_append ea (run_append (t := c) (run_append eb ?_) ?_)
      · rw [show 32 * n = 16 * (2 * n + 0) by omega]; exact ec
      · rw [show 32 * n + 16 = 16 * (2 * n + 1) by omega]; exact ed
    · refine (fa.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans ((fc.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans
        (fd.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩))
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega)
      · rw [List.mem_singleton.mp hr]; exact VG.Offset.sub_base _ (by omega)
      · rw [List.mem_singleton.mp hr]; exact VG.Offset.sub_base _ (by omega)
    · by_cases e' : j = n
      · subst e'
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
        · rw [blockAt_frame fd (by omega) (by omega) (by omega), bc, vs j (by omega)]
        · rw [bd, vs j (by omega)]
      · rw [blockAt_frame fd (by omega) (by omega) (by omega), blockAt_frame fc (by omega) (by omega) (by omega)]
        exact va j (by omega) e he

/-- What `crypt8` and `crypt1` need. -/
structure CPre (d : Direction) (R : Nat) (S : Addr) (n : Nat) (base : Reg) (s : State) : Prop where
  rounds : R = 18 ∨ R = 24
  r3 : s.gpr .r3 = S
  r28 : s.gpr .r28 = BitVec.ofNat 64 R
  r4 : s.gpr .r4 = BitVec.ofNat 64 (dirBit d)
  keys : KeysOk s S (R / 6)
  data : ∀ i < n, InRegions s.wr (s.gpr base + BitVec.ofNat 64 (16 * i)) 16

/-- And what they do. -/
structure CPost (d : Direction) (R : Nat) (S : Addr) (n : Nat) (base : Reg) (s t : State) : Prop where
  same : Same cgs allX s t
  frame : Frame [⟨s.gpr base, 16 * n⟩] s.mem t.mem
  blocks : ∀ i < n, blockAt t.mem (s.gpr base + BitVec.ofNat 64 (16 * i)) =
    blockFn (Spec.Camellia.subkeysAt s.mem S R) d (blockAt s.mem (s.gpr base + BitVec.ofNat 64 (16 * i)))

theorem base_ok {base : Reg} (hb : base ∉ cgs) : base ≠ .r0 ∧ base ≠ .r11 :=
  ⟨fun e => hb (e ▸ by decide), fun e => hb (e ▸ by decide)⟩

theorem inRegions_wr {s : State} {a : Addr} {n : Nat} (h : InRegions s.wr a n) : InRegions (s.rd ++ s.wr) a n := by
  obtain ⟨r, hr, hc⟩ := h; exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem crypt8_wp {R : Nat} {base : Reg} (hb : base ∉ cgs) (h : CPre d R S 8 base s) :
    WP isa (crypt8 base) s (CPost d R S 8 base s) := by
  have b0 := base_ok hb
  refine crypt_wp (d := d) (v := fun j e => preV d s.mem S (R / 6) (s.gpr base + BitVec.ofNat 64 (16 * (2 * j + e)))) h.rounds (by decide)
    h.r3 h.r28 h.r4 h.keys (fun a sa ma ca a8 a9 => ?_) fun c sc mc cc c8 c9 vc => ?_
  · obtain ⟨b, eb, sb, mb, vb⟩ := loadPairs_run b0 ca a8 a9 4 (by decide) fun i hi => by
      rw [sa.gpr _ hb, sa.rd, sa.wr]; exact inRegions_wr (h.data i hi)
    exact ⟨b, eb, sb, mb, fun j hj e he => by rw [vb j hj e he, sa.gpr _ hb, ma]; rfl⟩
  · obtain ⟨t, et, st, ft, vt⟩ := storePairs_run b0 cc c8 c9 4 (by decide) fun i hi => by rw [sc.gpr _ hb, sc.wr]; exact h.data i hi
    rw [sc.gpr _ hb] at ft vt
    rw [mc] at ft
    refine ⟨t, et, sc.trans (st.imp (by decide) (by decide)), ft, fun i hi => ?_⟩
    have q := vt (i / 2) (by omega) (i % 2) (by omega)
    rw [show 2 * (i / 2) + i % 2 = i by omega] at q
    exact q.trans (block_done h.rounds d s.mem S _ (by
      rw [vc (i / 2) (by omega) (i % 2) (by omega), show 2 * (i / 2) + i % 2 = i by omega]))

theorem crypt1_wp {R : Nat} {base : Reg} (hb : base ∉ cgs) (h : CPre d R S 1 base s) :
    WP isa (crypt1 base) s (CPost d R S 1 base s) := by
  have b0 := base_ok hb
  have d0 := h.data 0 (by decide)
  refine crypt_wp (d := d) (v := fun _ _ => preV d s.mem S (R / 6) (s.gpr base + BitVec.ofNat 64 0)) h.rounds (by decide)
    h.r3 h.r28 h.r4 h.keys (fun a sa ma ca a8 a9 => ?_) fun c sc mc cc c8 c9 vc => ?_
  · have dr : InRegions (a.rd ++ a.wr) (a.gpr base + BitVec.ofNat 64 0) 16 := by
      rw [sa.gpr _ hb, sa.rd, sa.wr]; exact inRegions_wr d0
    obtain ⟨b, eb, sb, mb, vb⟩ := loadPair_run b0 (o := 0) (o' := 0) (j := 0) (by decide) (by decide) (by decide) ca a8 a9 dr dr
    refine ⟨b, eb, sb.imp (fun _ h => h) (by decide), mb, fun j hj e he => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [vb e he, sa.gpr _ hb, ma, ite_self]; rfl
  · obtain ⟨a, ea, sa, ma, va⟩ := (whiten_run (s := c) (j := 0) (by decide) c8 c9).same
    have ta := sc.trans (sa.imp nil_sub (by decide))
    obtain ⟨t, et, st, -, ft, bt⟩ := storeHalf_run b0 (o := 0) (e := 0) (by decide) (by decide) (cc.keep (sa.imp nil_sub fun _ h => h))
      (by rw [ta.gpr _ hb, ta.wr]; exact d0) va
    rw [ta.gpr _ hb] at ft bt
    rw [ma, mc, BitVec.add_zero] at ft
    refine ⟨t, run_append ea et, ta.trans (st.imp (by decide) (by decide)), ft, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact bt.trans (block_done h.rounds d s.mem S _ (vc 0 (by decide) 0 (by decide)))

end VG.Proof.Camellia.PPC64LE
