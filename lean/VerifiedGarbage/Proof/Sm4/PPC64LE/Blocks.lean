module

public import VerifiedGarbage.Proof.Sm4.PPC64LE.Round
public import VerifiedGarbage.Spec.Aes.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Sm4.CtrCipher
import VerifiedGarbage.Proof.Sm4.Layout

/-!
# SM4 on PPC64LE's vector registers: tables, blocks and words

What the code around the rounds does (`Impl/Sm4/PPC64LE/Layers.lean`): the
tables and counts to their registers (`setup_run`), the words of four blocks
to a group (`loadGroup_run`) and back (`turnGroup_run`, `storeBlock_run`).
-/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.Sm4.PPC64LE
open VG.Impl.Sm4 (Lin)
open VG.Spec.Aes (bytesAt)

/-! ## Memory -/

theorem readBE_word (m : Mem) (p : Addr) (i : Nat) (hi : i < 4) :
    rev32 (m.readW (p + BitVec.ofNat 64 (4 * i)) 32) = Spec.Sm4.wordAt (Spec.Sm4.blockAt m p) (4 * i) := by
  rw [rev32_readW, Spec.Sm4.wordAt]
  rw [Proof.Sm4.blockAt_getD _ _ (by omega_using [hi]), Proof.Sm4.blockAt_getD _ _ (by omega_using [hi]),
    Proof.Sm4.blockAt_getD _ _ (by omega_using [hi]), Proof.Sm4.blockAt_getD _ _ (by omega_using [hi])]
  have add1 (j : Nat) : p + BitVec.ofNat 64 (j + 1) = p + BitVec.ofNat 64 j + 1 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl
  simp only [show 4 * i + 2 = (4 * i + 1) + 1 by omega_using [], show 4 * i + 3 = ((4 * i + 1) + 1) + 1 by omega_using [], add1]

theorem stored_bytes {m : Mem} {p : Addr} {z : Nat → BitVec 32}
    (h : ∀ i < 4, m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z (3 - i))) :
    bytesAt m p 16 = (Proof.Sm4.outBlock z).toList := by
  apply List.ext_getElem (by simp [bytesAt])
  intro i hi _
  obtain hi16 : i < 16 := by simpa [bytesAt] using hi
  simp only [bytesAt, List.getElem_map, List.getElem_range, Vector.getElem_toList]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain b := Mem.readW_byte m (p + BitVec.ofNat 64 (4 * (i / 4))) (i := i % 4) (by omega_using [])
  rw [VG.Offset.add_add, show 4 * (i / 4) + i % 4 = i by omega_using [], h (i / 4) (by omega_using [hi16])] at b
  rw [b, BitVec.getLsbD_extractLsb', Proof.Sm4.getLsbD_outBlock' z hi16 hj]
  simp only [hj, decide_true, Bool.true_and]
  change (byteRev32 (z (3 - i / 4))).getLsbD (8 * (i % 4) + j) = _
  rw [byteRev32_getLsbD _ (by omega_using [hj])]
  congr 1 <;> omega_using [hj]

/-- Bit `i` of a little-endian 32-bit word is bit `i % 8` of its byte `i / 8`. -/
theorem getLsbD_readW32' (m : Mem) (a : Addr) {i : Nat} (hi : i < 32) :
    (m.readW a 32).getLsbD i = (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
  rw [← Mem.extractLsb'_read m a (n := 4) (by omega_using [hi]), BitVec.getLsbD_extractLsb']
  simp only [Mem.readW, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show i % 8 < 8 from Nat.mod_lt _ (by decide)]
  congr 1; omega_using []

theorem schedule_readW (m : Mem) (p : Addr) (i : Nat) (hi : i < 32) :
    m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = (Spec.Sm4.scheduleAt m p).getD i 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Proof.Aes.getD_eq _ hi, getLsbD_readW32' m _ hj, VG.Offset.add_add]
  obtain h := Proof.Sm4.getLsbD_scheduleAt m p (i := i) (c := j / 8) (j := j % 8) hi (by omega_using [hj]) (by omega_using [])
  rw [show 8 * (j / 8) + j % 8 = j by omega_using []] at h
  rw [h]

/-- The block that `stxvd2x` writes from the words `z`, turned. -/
theorem stored_block {m : Mem} {p : Addr} {z : Nat → BitVec 32}
    (h : ∀ i < 4, m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z (3 - i))) :
    Spec.Sm4.blockAt m p = Proof.Sm4.outBlock z :=
  Vector.toList_inj.mp (by rw [← stored_bytes h, Proof.Sm4.bytesAt_eq_blockAt])

/-- A block outside a frame. -/
theorem blockAt_frame {m m' : Mem} {b : Addr} {o n d : Nat} (hf : Frame [⟨b + BitVec.ofNat 64 o, n⟩] m m')
    (h : d + 16 ≤ o ∨ o + n ≤ d) (hd : d + 16 ≤ 2 ^ 64) (ho : o + n ≤ 2 ^ 64) :
    Spec.Sm4.blockAt m' (b + BitVec.ofNat 64 d) = Spec.Sm4.blockAt m (b + BitVec.ofNat 64 d) := by
  refine Vector.ext fun i hi => ?_
  simp only [Spec.Sm4.blockAt, Vector.getElem_ofFn]
  refine hf.bytes (R := ⟨b + BitVec.ofNat 64 d, 16⟩) (fun r hr => ?_) (by show 16 ≤ 2 ^ 64; decide) hi
  rw [List.mem_singleton.mp hr]
  exact VG.Offset.disjoint b h hd ho

/-! ## `vperm` on words -/

theorem rev32_byte (x : BitVec 32) {k : Nat} (hk : k < 4) :
    (rev32 x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * (3 - k)) 8 := by
  obtain ⟨a, b, c, d⟩ := bytes4 (x.extractLsb' 0 8) (x.extractLsb' 8 8) (x.extractLsb' 16 8) (x.extractLsb' 24 8)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d

/-- Word `i` of `vperm` when the control's bytes select word `k` of the operands in reverse. -/
theorem vword_permR (n m c : BitVec 128) {i k : Nat} (hi : i < 4) (hk : k < 8)
    (hc : ∀ t < 4, (vbyte c (4 * i + t)).toNat % 32 = 4 * k + (3 - t)) :
    vword (permV n m c) i = rev32 (if k < 4 then vword n k else vword m (k - 4)) := by
  refine ext_bytes32 fun r hr => ?_
  rw [rev32_byte _ hr, ← vbyte_vword _ hi hr, permV, vbyte_packed _ (by omega)]
  simp only [hc (3 - r) (by omega)]
  by_cases h : k < 4
  · simp only [h, ite_true, show 4 * k + (3 - (3 - r)) < 16 by omega]
    rw [← vbyte_vword _ h (by omega : 3 - r < 4)]
  · simp only [h, ite_false, show ¬ 4 * k + (3 - (3 - r)) < 16 by omega]
    rw [← vbyte_vword _ (by omega : k - 4 < 4) (by omega : 3 - r < 4)]
    congr 1; omega

/-- The controls in their registers. -/
structure Ctls (f : VSR → BitVec 128) : Prop where
  c0 : TabOk (f (.v .v3)) ctl0
  c1 : TabOk (f (.v .v4)) ctl1
  hi : TabOk (f (.v .v5)) ctlHi
  lo : TabOk (f (.v .v6)) ctlLo

theorem Ctls.congr {f g : VSR → BitVec 128} (h : Ctls f) (e : ∀ x ∈ consts, g x = f x) : Ctls g := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e _ (by decide)]
  exacts [h.c0, h.c1, h.hi, h.lo]

theorem ctl_vals : ∀ i < 4, ∀ t < 4,
    (ctl0.getD (4 * i + t) 0).toNat % 32 = 4 * (i / 2 * 2 + i % 2 * 4) + (3 - t) ∧
    (ctl1.getD (4 * i + t) 0).toNat % 32 = 4 * (i / 2 * 2 + 1 + i % 2 * 4) + (3 - t) ∧
    (ctlHi.getD (4 * i + t) 0).toNat % 32 = 4 * (i % 2 + i / 2 * 4) + t ∧
    (ctlLo.getD (4 * i + t) 0).toNat % 32 = 4 * (2 + i % 2 + i / 2 * 4) + t := by decide

theorem perm0 {c : BitVec 128} (h : TabOk c ctl0) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV a b c) i = rev32 (if i % 2 = 0 then vword a i else vword b (i - 1)) := by
  rw [vword_permR a b c hi (by omega : i / 2 * 2 + i % 2 * 4 < 8) fun t ht => by
    rw [h _ (by omega)]; exact (ctl_vals i hi t ht).1]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem perm1 {c : BitVec 128} (h : TabOk c ctl1) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV a b c) i = rev32 (if i % 2 = 0 then vword a (i + 1) else vword b i) := by
  rw [vword_permR a b c hi (by omega : i / 2 * 2 + 1 + i % 2 * 4 < 8) fun t ht => by
    rw [h _ (by omega)]; exact (ctl_vals i hi t ht).2.1]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem permHi {c : BitVec 128} (h : TabOk c ctlHi) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV a b c) i = if i < 2 then vword a i else vword b (i - 2) := by
  rw [vword_permV a b c hi (by omega : i % 2 + i / 2 * 4 < 8) fun t ht => by
    rw [h _ (by omega)]; exact (ctl_vals i hi t ht).2.2.1]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem permLo {c : BitVec 128} (h : TabOk c ctlLo) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV a b c) i = if i < 2 then vword a (i + 2) else vword b i := by
  rw [vword_permV a b c hi (by omega : 2 + i % 2 + i / 2 * 4 < 8) fun t ht => by
    rw [h _ (by omega)]; exact (ctl_vals i hi t ht).2.2.2]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

/-! ## Code that also writes general registers and memory -/

/-- What `t` keeps of `s`, but for the registers `gs` and `ch`, and memory. -/
structure Same (gs : List Reg) (ch : List VSR) (s t : State) : Prop where
  gpr : ∀ r, r ∉ gs → t.gpr r = s.gpr r
  vec : ∀ x, x ∉ ch → t.readX x = s.readX x
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  lr : t.lr = s.lr
  syms : t.syms = s.syms

theorem Same.refl (gs : List Reg) (ch : List VSR) (s : State) : Same gs ch s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {gs : List Reg} {ch : List VSR} {s t u : State} (h : Same gs ch s t) (k : Same gs ch t u) :
    Same gs ch s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), fun x hx => (k.vec x hx).trans (h.vec x hx), k.rd.trans h.rd,
    k.wr.trans h.wr, k.sp.trans h.sp, k.lr.trans h.lr, k.syms.trans h.syms⟩

theorem Same.imp {gs gs' : List Reg} {ch ch' : List VSR} {s t : State} (h : Same gs ch s t) (hg : ∀ r ∈ gs, r ∈ gs')
    (hc : ∀ x ∈ ch, x ∈ ch') : Same gs' ch' s t :=
  ⟨fun r hr => h.gpr r fun k => hr (hg r k), fun x hx => h.vec x fun k => hx (hc x k), h.rd, h.wr, h.sp, h.lr, h.syms⟩

theorem Same.write (s : State) (r : Reg) (v : BitVec 64) : Same [r] [] s (s.write r v) :=
  ⟨fun _ hq => gpr_write_of_ne _ _ fun e => hq (e ▸ List.mem_singleton_self _), fun x _ => readX_write s r v x,
    rfl, rfl, rfl, rfl, rfl⟩

theorem Same.writeX (s : State) (d : VSR) (v : BitVec 128) : Same [] [d] s (s.writeX d v) := by
  obtain ⟨a, b, c, d', e, f, g⟩ := (OnlyX.writeX s d v).facts
  exact ⟨fun _ _ => by rw [a], fun x hx => readX_writeX_of_ne _ _ fun e => hx (e ▸ List.mem_singleton_self _), c, d',
    e, f, g⟩

theorem Same.mem {gs : List Reg} {ch : List VSR} {s t : State} (h : Same gs ch s t) (m : Mem) :
    Same gs ch s { t with mem := m } :=
  ⟨h.gpr, fun x hx => (by cases x <;> rfl : _ = t.readX x).trans (h.vec x hx), h.rd, h.wr, h.sp, h.lr, h.syms⟩

theorem nil_sub {α : Type} {l : List α} : ∀ x ∈ ([] : List α), x ∈ l := fun _ h => absurd h List.not_mem_nil

/-- A run on vector registers. -/
theorem VRun.same {is : List Instr} {s : State} {ch : List VSR} {P : State → Prop} (h : VRun is s ch P) :
    ∃ t, runBlock isa is s = some t ∧ Same [] ch s t ∧ t.mem = s.mem ∧ P t := by
  obtain ⟨t, e, o, f, p⟩ := h
  obtain ⟨a, b, c, d, e', f', g⟩ := o.facts
  exact ⟨t, e, ⟨fun _ _ => by rw [a], f, c, d, e', f', g⟩, b, p⟩

theorem run_append {a b : List Instr} {s t u : State} (h : runBlock isa a s = some t) (k : runBlock isa b t = some u) :
    runBlock isa (a ++ b) s = some u := by
  rw [VG.Interleave.runBlock_append, h, Option.bind_some, k]

/-! ## The tables -/

/-- Table `k` as `lxvd2xTbl` loads it. -/
abbrev tval (k : Nat) : BitVec 128 := tableWords.getD (2 * k) 0 ++ tableWords.getD (2 * k + 1) 0

theorem tval_ok : (TabOk (tval 0) inLo ∧ TabOk (tval 1) inHi ∧ TabOk (tval 2) outLo ∧ TabOk (tval 3) outHi) ∧
    TabOk (tval 4) ctl0 ∧ TabOk (tval 5) ctl1 ∧ TabOk (tval 6) ctlHi ∧ TabOk (tval 7) ctlLo := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> (intro j hj; revert j; decide)

theorem treg_inj : ∀ a < 8, ∀ b < 8, treg a = treg b → a = b := by decide

theorem lxvd2xTbl_ok {s : State} {d : VReg} {a b : Reg} {name : String} {ws : List (BitVec 64)} {k : Nat}
    (ha : a ≠ .r0) (h : s.gpr a = s.syms name) (hb : (s.gpr b).toNat = 16 * k) (hk : 2 * k + 2 ≤ ws.length) :
    exec (.lxvd2xTbl d a b name ws) s = some (s.writeX (.v d) (ws.getD (2 * k) 0 ++ ws.getD (2 * k + 1) 0)) := by
  simp only [exec, h, hb, ha, show 16 * k / 8 = 2 * k by omega, show 16 * k % 8 = 0 by omega, hk, ne_eq,
    not_false_eq_true, and_self, ↓reduceIte]
  rfl

theorem tableAddr_run (s : State) :
    ∃ t, runBlock isa tableAddr s = some t ∧ Same [.r0, .r10] [] s t ∧ t.mem = s.mem ∧ t.gpr .r10 = t.syms tableSym := by
  let a := s.write .r0 s.lr
  let b : State := { a.write .r10 (a.syms tableSym) with lr := a.unknowns 0, unknowns := fun n => a.unknowns (n + 1) }
  refine ⟨{ b with lr := b.gpr .r0 }, by rw [tableAddr, runBlock_cons, exec_mflr, runStep_some, runBlock_cons, exec_adrSym (by decide), runStep_some,
    runBlock_cons, exec_mtlr, runStep_some, runBlock_nil], ⟨fun r hr => ?_, fun x _ => ?_, rfl, rfl, rfl, ?_, rfl⟩, rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (gpr_write_of_ne a _ hr.2).trans (gpr_write_of_ne s _ hr.1)
  · cases x <;> rfl
  · exact (gpr_write_of_ne a (r := .r10) (r' := .r0) (a.syms tableSym) (by decide)).trans (gpr_write_self s .r0 _)
  · exact gpr_write_self a .r10 _

theorem loadT_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) : ∀ n ≤ 8,
    ∃ t, runBlock isa ((List.range n).flatMap fun k =>
        [.li .r11 (16 * k), .lxvd2xTbl (treg k) .r10 .r11 tableSym tableWords]) s = some t ∧
      Same [.r11] ((List.range n).map fun k => .v (treg k)) s t ∧ t.mem = s.mem ∧
      ∀ k < n, t.readX (.v (treg k)) = tval k := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, rfl, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, ma, va⟩ := ih (by omega)
    let b := a.write .r11 (BitVec.ofNat 64 (16 * n))
    have eb : exec (.lxvd2xTbl (treg n) .r10 .r11 tableSym tableWords) b = some (b.writeX (.v (treg n)) (tval n)) :=
      lxvd2xTbl_ok (by decide) ((gpr_write_of_ne _ _ (by decide)).trans ((sa.gpr _ (by decide)).trans (h10.trans (congrFun sa.syms.symm _))))
        (by rw [gpr_write_self, BitVec.toNat_ofNat]; omega) (by show _ ≤ 16; omega)
    refine ⟨b.writeX (.v (treg n)) (tval n), ?_, ?_, ?_, fun k hk => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine run_append ea ?_
      rw [runBlock_cons, exec_li (by omega), runStep_some, runBlock_cons, eb, runStep_some, runBlock_nil]
    · refine (sa.imp (fun _ h => h) fun x hx => ?_).trans
        (((Same.write a _ _).imp (fun _ h => h) nil_sub).trans ((Same.writeX b _ _).imp nil_sub fun x hx => ?_))
      · rw [List.range_succ, List.map_append]; exact List.mem_append_left _ hx
      · rw [List.range_succ, List.map_append]; exact List.mem_append_right _ hx
    · exact (OnlyX.writeX b _ _).mem.trans ma
    · by_cases e : k = n
      · subst e; exact readX_writeX_self _ _ _
      · rw [readX_writeX_of_ne _ _ fun h => e (treg_inj k (by omega) n (by omega) (VSR.v.inj h)), readX_write]
        exact va k (by omega)

theorem loadTables_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa loadTables s = some t ∧ Same [.r11] consts s t ∧ t.mem = s.mem ∧
      Tabs (t.readX (.v .v12)) (t.readX (.v .v13)) (t.readX (.v .v14)) (t.readX (.v .v15)) ∧ Ctls t.readX := by
  obtain ⟨t, e, sm, m, v⟩ := loadT_run s h10 8 (by decide)
  obtain ⟨⟨a, b, c, d⟩, w, x, y, z⟩ := tval_ok
  refine ⟨t, e, sm.imp (fun _ h => h) (by decide), m, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [show VReg.v12 = treg 0 from rfl, v 0 (by decide)]; exact a
  · rw [show VReg.v13 = treg 1 from rfl, v 1 (by decide)]; exact b
  · rw [show VReg.v14 = treg 2 from rfl, v 2 (by decide)]; exact c
  · rw [show VReg.v15 = treg 3 from rfl, v 3 (by decide)]; exact d
  · rw [show VReg.v3 = treg 4 from rfl, v 4 (by decide)]; exact w
  · rw [show VReg.v4 = treg 5 from rfl, v 5 (by decide)]; exact x
  · rw [show VReg.v5 = treg 6 from rfl, v 6 (by decide)]; exact y
  · rw [show VReg.v6 = treg 7 from rfl, v 7 (by decide)]; exact z

/-- The counts' registers. -/
def rotRegs : List VSR := [.v .v7, .v .v8, .v .v9, .v .v10, .v .v11]

theorem exec_splatImm {s : State} {d : VReg} {n : Int} (h : -16 ≤ n ∧ n < 16) :
    exec (.vop (.splatImm true d n)) s = some (s.writeX (.v d) (ofVWords fun _ => BitVec.ofInt 32 n)) := by
  show (VOp.eval s.vpr (.splatImm true d n)).map _ = _
  simp only [VOp.eval, h, and_self, ite_true, Option.map_some]
  rfl

theorem count_splat {n : Int} {k : Nat} (h : (BitVec.ofInt 32 n).toNat % 32 = k) :
    Count k (ofVWords fun _ => BitVec.ofInt 32 n) := fun i hi => by rw [vword_ofVWords _ hi]; exact h

theorem setRots_run (l : Lin) (s : State) :
    VRun (setRots l) s rotRegs fun t => ∀ p ∈ cnt l, Count p.2 (t.readX (.v p.1)) := by
  cases l
  · refine .one (exec_splatImm (by decide)) (by decide) (.one (exec_splatImm (by decide)) (by decide)
      (.one (exec_splatImm (by decide)) (by decide) (.one (exec_splatImm (by decide)) (by decide)
        (.one (exec_splatImm (by decide)) (by decide) (.nil fun p hp => ?_)))))
    simp only [cnt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false] <;> exact count_splat (by decide)
  · refine .one (exec_splatImm (by decide)) (by decide) (.one (exec_splatImm (by decide)) (by decide)
      (.one (exec_splatImm (by decide)) (by decide) (.nil fun p hp => ?_)))
    simp only [cnt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false] <;> exact count_splat (by decide)

theorem setup_run (l : Lin) (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa (loadTables ++ setRots l) s = some t ∧ Same [.r11] consts s t ∧ t.mem = s.mem ∧
      Regs l t.readX ∧ Ctls t.readX := by
  obtain ⟨a, ea, sa, ma, ta, ca⟩ := loadTables_run s h10
  obtain ⟨b, eb, sb, mb, cb⟩ := (setRots_run l a).same
  refine ⟨b, run_append ea eb, sa.trans (sb.imp nil_sub (by decide)), mb.trans ma, ⟨?_, cb⟩, ?_⟩
  · rw [sb.vec _ (by decide), sb.vec _ (by decide), sb.vec _ (by decide), sb.vec _ (by decide)]; exact ta
  · obtain ⟨c, d, e, f⟩ := ca
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sb.vec _ (by decide)] <;> with_reducible assumption

/-! ## The words of four blocks -/

/-- The registers of the blocks and the transposes. -/
def bch : List VSR := [.v .v0, .v .v1, .v .v2, .v .v16, .v .v17]

theorem breg_inj : ∀ a < 4, ∀ b < 4, breg a = breg b → a = b := by decide
theorem breg_mem : ∀ a < 4, VSR.v (breg a) ∈ bch := by decide

theorem loads_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (off : Nat → Nat) (s : State)
    (ho : ∀ k < 4, off k < 2 ^ 15)
    (hr : ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (off k)) 16) : ∀ n ≤ 4,
    ∃ t, runBlock isa ((List.range n).flatMap fun k => [.li .r11 (off k), .lxvd2x (breg k) base .r11]) s = some t ∧
      Same [.r11] bch s t ∧ t.mem = s.mem ∧
      ∀ k < n, t.readX (.v (breg k)) = swapDwords (s.mem.read (s.gpr base + BitVec.ofNat 64 (off k)) 16) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, rfl, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, ma, va⟩ := ih (by omega)
    let b := a.write .r11 (BitVec.ofNat 64 (off n))
    have hbase : b.gpr base + b.gpr .r11 = s.gpr base + BitVec.ofNat 64 (off n) := by
      rw [gpr_write_self, gpr_write_of_ne _ _ hb.2, sa.gpr _ (by simpa using hb.2)]
    have eb := exec_lxvd2x (breg n) base .r11 b hb.1 (by
      rw [hbase]; show InRegions (a.rd ++ a.wr) _ _; rw [sa.rd, sa.wr]; exact hr n (by omega))
    rw [hbase, show b.mem = s.mem from ma, writeV_eq] at eb
    refine ⟨b.writeX (.v (breg n)) (swapDwords (s.mem.read (s.gpr base + BitVec.ofNat 64 (off n)) 16)), ?_,
      sa.trans (((Same.write a _ _).imp (fun _ h => h) nil_sub).trans
        ((Same.writeX b (.v (breg n)) _).imp nil_sub fun x hx => by
          rw [List.mem_singleton.mp hx]; exact breg_mem n (by omega))),
      (OnlyX.writeX b _ _).mem.trans ma, fun k hk => ?_⟩
    rotate_left
    · by_cases e : k = n
      · subst e; exact readX_writeX_self _ _ _
      · rw [readX_writeX_of_ne _ _ fun h => e (breg_inj k (by omega) n (by omega) (VSR.v.inj h)), readX_write]
        exact va k (by omega)
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine run_append ea ?_
      rw [runBlock_cons, exec_li (ho n (by omega)), runStep_some, runBlock_cons, eb, runStep_some, runBlock_nil]

/-- The transpose of four blocks, to the registers `a b c d`. -/
theorem transpose_run {s : State} (h : Ctls s.readX) {a b c d : VSR}
    (ha : a ∉ bch ∧ a ∉ consts) (hb : b ∉ bch ∧ b ∉ consts) (hc : c ∉ bch ∧ c ∉ consts)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    VRun ([vperm .v17 .v0 .v1 .v4, vperm .v0 .v0 .v1 .v3, vperm .v1 .v2 .v16 .v4, vperm .v2 .v2 .v16 .v3,
      vperm .v16 .v17 .v1 .v5, vmov a (.v .v16), vperm .v16 .v0 .v2 .v5, vmov b (.v .v16),
      vperm .v16 .v17 .v1 .v6, vmov c (.v .v16), vperm .v16 .v0 .v2 .v6, vmov d (.v .v16)]) s ([a, b, c, d] ++ bch) fun t =>
      ∀ e < 4, vword (t.readX a) e = rev32 (vword (s.readX (.v (breg e))) 1) ∧
        vword (t.readX b) e = rev32 (vword (s.readX (.v (breg e))) 0) ∧
        vword (t.readX c) e = rev32 (vword (s.readX (.v (breg e))) 3) ∧
        vword (t.readX d) e = rev32 (vword (s.readX (.v (breg e))) 2) := by
  have na : ∀ {x r}, x ∉ bch → .v r ∈ bch → VSR.v r ≠ x := fun h m e => h (e ▸ m)
  have nc : ∀ {x r}, x ∉ consts → .v r ∈ consts → VSR.v r ≠ x := fun h m e => h (e ▸ m)
  have M : ∀ x ∈ bch, x ∈ [a, b, c, d] ++ bch := fun x h => List.mem_append_right _ h
  refine .one exec_perm (M _ (by decide)) (.one exec_perm (M _ (by decide)) (.one exec_perm (M _ (by decide))
    (.one exec_perm (M _ (by decide)) (.one exec_perm (M _ (by decide)) (.one exec_mov (by simp)
      (.one exec_perm (M _ (by decide)) (.one exec_mov (by simp) (.one exec_perm (M _ (by decide))
        (.one exec_mov (by simp) (.one exec_perm (M _ (by decide)) (.one exec_mov (by simp) (.nil fun e he => ?_))))))))))))
  simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, hab, hac, had, hbc, hbd, hcd,
    na ha.1 (r := .v0) (by decide), na ha.1 (r := .v1) (by decide), na ha.1 (r := .v2) (by decide), na ha.1 (r := .v17) (by decide),
    na hb.1 (r := .v0) (by decide), na hb.1 (r := .v1) (by decide), na hb.1 (r := .v2) (by decide), na hb.1 (r := .v17) (by decide),
    na hc.1 (r := .v0) (by decide), na hc.1 (r := .v2) (by decide),
    (na ha.1 (r := .v16) (by decide)).symm, (na hb.1 (r := .v16) (by decide)).symm, (na hc.1 (r := .v16) (by decide)).symm,
    nc ha.2 (r := .v5) (by decide), nc ha.2 (r := .v6) (by decide),
    nc hb.2 (r := .v6) (by decide), nc hc.2 (r := .v6) (by decide)]
  rw [permHi h.hi _ _ he, permHi h.hi _ _ he, permLo h.lo _ _ he, permLo h.lo _ _ he]
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, perm0 h.c0 _ _ (i := 0) (by decide),
      perm0 h.c0 _ _ (i := 1) (by decide), perm0 h.c0 _ _ (i := 2) (by decide), perm0 h.c0 _ _ (i := 3) (by decide),
      perm1 h.c1 _ _ (i := 0) (by decide), perm1 h.c1 _ _ (i := 1) (by decide), perm1 h.c1 _ _ (i := 2) (by decide),
      perm1 h.c1 _ _ (i := 3) (by decide)] <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The registers of group `j`'s words. -/
def gregs (j : Nat) : List VSR := [xr (4 * j), xr (4 * j + 1), xr (4 * j + 2), xr (4 * j + 3)]

theorem xr_bch : ∀ a < 16, xr a ∉ bch ∧ xr a ∉ consts := by decide

theorem loadGroup_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (off : Nat → Nat) {j : Nat} (hj : j < 4) (s : State)
    (h : Ctls s.readX) (ho : ∀ k < 4, off k < 2 ^ 15)
    (hr : ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (off k)) 16) :
    ∃ t, runBlock isa (loadGroup base off j) s = some t ∧ Same [.r11] (gregs j ++ bch) s t ∧ t.mem = s.mem ∧
      ∀ e < 4, ∀ w < 4, lane t.readX j e w =
        Proof.Sm4.ofBlock (Spec.Sm4.blockAt s.mem (s.gpr base + BitVec.ofNat 64 (off e))) w := by
  obtain ⟨a, ea, sa, ma, va⟩ := loads_run hb off s ho hr 4 (by decide)
  have ne : ∀ x < 4, ∀ y < 4, x ≠ y → xr (4 * j + x) ≠ xr (4 * j + y) := fun x hx y hy h e =>
    h (by have := xr_inj _ (by omega) _ (by omega) e; omega)
  obtain ⟨b, eb, sb, mb, vb⟩ := (transpose_run (s := a) (h.congr fun x hx => sa.vec x fun hm =>
      (show ∀ x ∈ consts, x ∉ bch by decide) x hx hm) (xr_bch (4 * j + 0) (by omega)) (xr_bch (4 * j + 1) (by omega))
    (xr_bch (4 * j + 2) (by omega)) (ne 0 (by decide) 1 (by decide) (by decide))
    (ne 0 (by decide) 2 (by decide) (by decide)) (ne 0 (by decide) 3 (by decide) (by decide))
    (ne 1 (by decide) 2 (by decide) (by decide)) (ne 1 (by decide) 3 (by decide) (by decide))
    (ne 2 (by decide) 3 (by decide) (by decide))).same
  refine ⟨b, run_append ea eb, (sa.imp (fun _ h => h) fun _ h => List.mem_append_right _ h).trans
    (sb.imp nil_sub fun _ h => h), mb.trans ma, fun e he w hw => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := vb e he
  have key : ∀ i < 4, rev32 (vword (a.readX (.v (breg e))) (i ^^^ 1)) =
      Proof.Sm4.ofBlock (Spec.Sm4.blockAt s.mem (s.gpr base + BitVec.ofNat 64 (off e))) i := fun i hi => by
    rw [va e he, vword_load _ _ (xor1_lt hi), xor1_xor1, readBE_word _ _ _ hi]; rfl
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
  · exact h0.trans (key 0 (by decide))
  · exact h1.trans (key 1 (by decide))
  · exact h2.trans (key 2 (by decide))
  · exact h3.trans (key 3 (by decide))

/-! ## And back -/

/-- What `turnGroup` leaves of the words `z e` of block `e`. -/
def Turned (f : VSR → BitVec 128) (z : Nat → Nat → BitVec 32) : Prop :=
  ∀ e < 4, ∀ i < 2, vword (f (.v (if e < 2 then .v2 else .v1))) (2 * i + e % 2) = z e (2 - 2 * i) ∧
    vword (f (.v (if e < 2 then .v17 else .v0))) (2 * i + e % 2) = z e (3 - 2 * i)

theorem turnGroup_run {s : State} (h : Ctls s.readX) {j : Nat} (hj : j < 4) :
    VRun (turnGroup j) s bch fun t => Turned t.readX (lane s.readX j) := by
  have na : ∀ k < 4, ∀ r, .v r ∈ bch → xr (4 * j + k) ≠ .v r := fun k hk r m e => (xr_bch (4 * j + k) (by omega)).1 (e ▸ m)
  refine .one exec_mov (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide)
    (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide)
      (.nil fun e he i hi => ?_))))))))
  have n0 := fun r m => na 0 (by decide) r m
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, Nat.reduceLT, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceAdd, Nat.reduceSub, na 2 (by decide) .v0 (by decide), na 1 (by decide) .v0 (by decide),
      na 1 (by decide) .v1 (by decide), show xr (4 * j) ≠ .v .v0 from n0 _ (by decide),
      show xr (4 * j) ≠ .v .v1 from n0 _ (by decide), show xr (4 * j) ≠ .v .v2 from n0 _ (by decide),
      permHi h.hi _ _ (i := 0) (by decide), permHi h.hi _ _ (i := 1) (by decide), permHi h.hi _ _ (i := 2) (by decide),
      permHi h.hi _ _ (i := 3) (by decide), permLo h.lo _ _ (i := 0) (by decide), permLo h.lo _ _ (i := 1) (by decide),
      permLo h.lo _ _ (i := 2) (by decide), permLo h.lo _ _ (i := 3) (by decide)] <;>
    exact ⟨rfl, rfl⟩

/-- The last `vperm` of a block, from the words it takes of its operands. -/
theorem storePerm {x : BitVec 128} {z : Nat → BitVec 32} {a b c d : BitVec 32} (h3 : b = z 3) (h2 : a = z 2) (h1 : d = z 1)
    (h0 : c = z 0) (x0 : vword x 0 = rev32 a) (x1 : vword x 1 = rev32 b) (x2 : vword x 2 = rev32 c)
    (x3 : vword x 3 = rev32 d) : ∀ i < 4, vword x (i ^^^ 1) = rev32 (z (3 - i)) := by
  subst h3 h2 h1 h0
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  exacts [x1, x0, x3, x2]

theorem storeBlock_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {off k : Nat} (hk : k < 4) {s : State}
    (h : Ctls s.readX) {z : Nat → Nat → BitVec 32} (hz : Turned s.readX z) (ho : off < 2 ^ 15)
    (hw : InRegions s.wr (s.gpr base + BitVec.ofNat 64 off) 16) :
    ∃ t, runBlock isa (storeBlock base off k) s = some t ∧ Same [.r11] [.v .v16] s t ∧
      Frame [⟨s.gpr base + BitVec.ofNat 64 off, 16⟩] s.mem t.mem ∧
      Spec.Sm4.blockAt t.mem (s.gpr base + BitVec.ofNat 64 off) = Proof.Sm4.outBlock (z k) := by
  obtain ⟨x, ex, hx⟩ : ∃ x, exec (if k < 2 then vperm .v16 .v2 .v17 (if k = 0 then .v3 else .v4)
      else vperm .v16 .v1 .v0 (if k = 2 then .v3 else .v4)) s = some (s.writeX (.v .v16) x) ∧
      ∀ i < 4, vword x (i ^^^ 1) = rev32 (z k (3 - i)) := by
    have t0 := hz k hk 0 (by decide)
    have t1 := hz k hk 1 (by decide)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, ite_true, ite_false,
        show (1 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 2 by decide] at t0 t1 ⊢
    · exact ⟨_, exec_perm, storePerm t0.2 t0.1 t1.2 t1.1 (perm0 h.c0 _ _ (by decide)) (perm0 h.c0 _ _ (by decide))
        (perm0 h.c0 _ _ (by decide)) (perm0 h.c0 _ _ (by decide))⟩
    · exact ⟨_, exec_perm, storePerm t0.2 t0.1 t1.2 t1.1 (perm1 h.c1 _ _ (by decide)) (perm1 h.c1 _ _ (by decide))
        (perm1 h.c1 _ _ (by decide)) (perm1 h.c1 _ _ (by decide))⟩
    · exact ⟨_, exec_perm, storePerm t0.2 t0.1 t1.2 t1.1 (perm0 h.c0 _ _ (by decide)) (perm0 h.c0 _ _ (by decide))
        (perm0 h.c0 _ _ (by decide)) (perm0 h.c0 _ _ (by decide))⟩
    · exact ⟨_, exec_perm, storePerm t0.2 t0.1 t1.2 t1.1 (perm1 h.c1 _ _ (by decide)) (perm1 h.c1 _ _ (by decide))
        (perm1 h.c1 _ _ (by decide)) (perm1 h.c1 _ _ (by decide))⟩
  let a := s.writeX (.v .v16) x
  let b := a.write .r11 (BitVec.ofNat 64 off)
  have hbase : b.gpr base + b.gpr .r11 = s.gpr base + BitVec.ofNat 64 off := by
    rw [gpr_write_self, gpr_write_of_ne _ _ hb.2]; rfl
  have ec := exec_stxvd2x .v16 base .r11 b hb.1 (by rw [hbase]; exact hw)
  rw [hbase, show b.vpr .v16 = x from readX_writeX_self s (.v .v16) x] at ec
  refine ⟨_, by rw [storeBlock, runBlock_cons, ex, runStep_some, runBlock_cons, exec_li ho, runStep_some, runBlock_cons, ec,
    runStep_some, runBlock_nil], ?_, ?_, ?_⟩
  · have sa := ((Same.writeX s (.v .v16) x).imp (gs' := [.r11]) nil_sub fun _ h => h).trans
      ((Same.write a .r11 (BitVec.ofNat 64 off)).imp (fun _ h => h) nil_sub)
    exact ⟨sa.gpr, fun y hy => (by cases y <;> rfl : _ = b.readX y).trans (sa.vec y hy), sa.rd, sa.wr, sa.sp, sa.lr, sa.syms⟩
  · intro y hy
    exact ite_eq_right (fun h => hy _ List.mem_cons_self h)
  · refine stored_block fun i hi => ?_
    exact (readW_store _ _ _ hi).trans (hx i hi)

end VG.Proof.Sm4.PPC64LE
