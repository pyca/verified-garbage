module

public import VerifiedGarbage.Impl.VBlocks.PPC64LE
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.PPC64LE.VSR
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes
public import VerifiedGarbage.Proof.VBlocks.PPC64LE.Affine
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector

/-!
# Code on PPC64LE's vector registers

What the proofs of `Impl/VBlocks/PPC64LE.lean`'s ciphers share: the values of
the vector instructions they use, on words and bytes, code that writes only
vector registers (`VRun`), what other code keeps (`Same`), the affine map on
every byte (`affine_run`) and loading the tables (`symAddr_run`,
`loadTbls_run`); the big-endian words of four blocks to a group
(`loadGroup_run`) and back (`turnGroup_run`, `storeBlock_run`), and of up to
sixteen blocks (`loadGroups_run`, `storeGroups_run`).
-/

@[expose] public section

namespace VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.VBlocks.PPC64LE

/-! ## Bytes of words -/

theorem vbyte_vword (x : BitVec 128) {i k : Nat} (hi : i < 4) (hk : k < 4) :
    vbyte x (4 * i + (3 - k)) = (vword x i).extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [vbyte, vword, BitVec.getLsbD_extractLsb', hr, show 8 * k + r < 32 by omega, decide_true, Bool.true_and]
  exact congrArg _ (by omega)

theorem ext_bytes32 {x y : BitVec 32} (h : ∀ k < 4, x.extractLsb' (8 * k) 8 = y.extractLsb' (8 * k) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (BitVec.getLsbD · (i % 8)) (h (i / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at e
  exact e

theorem bytes4 (a3 a2 a1 a0 : BitVec 8) :
    (a3 ++ a2 ++ a1 ++ a0).extractLsb' 0 8 = a0 ∧ (a3 ++ a2 ++ a1 ++ a0).extractLsb' 8 8 = a1 ∧
    (a3 ++ a2 ++ a1 ++ a0).extractLsb' 16 8 = a2 ∧ (a3 ++ a2 ++ a1 ++ a0).extractLsb' 24 8 = a3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    repeat' split
    all_goals first | omega | (congr 1; omega_using [])

/-! ## The instructions' values -/

/-- Every word rotated left by `n`. -/
def rotV (n : Nat) (x : BitVec 128) : BitVec 128 := ofVWords fun i => (vword x i).rotateLeft n

theorem vword_rotV (n : Nat) (x : BitVec 128) {i : Nat} (hi : i < 4) : vword (rotV n x) i = (vword x i).rotateLeft n :=
  vword_ofVWords _ hi

theorem vword_xor (x y : BitVec 128) (i : Nat) : vword (x ^^^ y) i = vword x i ^^^ vword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hj, decide_true, Bool.true_and]

theorem vword_and (x y : BitVec 128) (i : Nat) : vword (x &&& y) i = vword x i &&& vword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hj, decide_true, Bool.true_and]

/-- What `vsel` computes. -/
def selV (n m c : BitVec 128) : BitVec 128 := (n &&& ~~~c) ||| (m &&& c)

/-- The nibble below bit 4 of a rotation by 28 is the one above it. -/
theorem rot28_nibble (w : BitVec 32) {k : Nat} (hk : k < 4) :
    (w.rotateLeft 28).extractLsb' (8 * k) 8 &&& 15#8 = w.extractLsb' (8 * k) 8 >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  have hm : ∀ r < 8, (15#8).getLsbD r = decide (r < 4) := by decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hr, decide_true, Bool.true_and,
    hm r hr, BitVec.getLsbD_rotateLeft]
  by_cases h : r < 4
  · simp only [h, decide_true, Bool.and_true, show 8 * k + r < 28 % 32 by omega, ite_true, show 4 + r < 8 by omega,
      Bool.true_and]
    exact congrArg _ (by omega)
  · simp only [h, decide_false, Bool.and_false, show ¬ 4 + r < 8 by omega, Bool.false_and]

/-- `vperm` of a table with itself looks up the low nibbles. -/
theorem vbyte_look {T : BitVec 128} {t : Vector Byte 16} (hT : TabOk T t) (c : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (permV T T c) i = t.getD (vbyte c i &&& 15#8).toNat 0 := by
  have e : (vbyte c i &&& 15#8).toNat = (vbyte c i).toNat % 16 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [permV, vbyte_packed _ hi, e]
  simp only
  split
  · rw [hT _ (by omega)]; congr 1; omega
  · rw [hT _ (by omega)]; congr 1; omega

/-- A lookup in two tables: bit 4 of the index chooses `t0`. -/
theorem vbyte_look2 {T1 T0 c : BitVec 128} {t1 t0 : Vector Byte 16} (h1 : TabOk T1 t1) (h0 : TabOk T0 t0) {i : Nat} {p : Prop}
    [Decidable p] {b : Byte} (hi : i < 16) (hc : (vbyte c i).toNat % 32 = (b &&& 15#8).toNat + (if p then 16 else 0)) :
    vbyte (permV T1 T0 c) i = (if p then t0 else t1).getD (b &&& 15#8).toNat 0 := by
  have l : (b &&& 15#8).toNat < 16 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [permV, vbyte_packed _ hi]
  simp only [hc]
  by_cases hk : p
  · simp only [hk, ite_true, show ¬ (b &&& 15#8).toNat + 16 < 16 by omega, ite_false, Nat.add_sub_cancel]
    exact h0 _ l
  · simp only [hk, ite_false, Nat.add_zero, l, ite_true]
    exact h1 _ l

/-- The affine map of the tables `T` and `U`. -/
def affV (T U x : BitVec 128) : BitVec 128 := permV T T x ^^^ permV U U (rotV 28 x)

theorem vbyte_affV {T U : BitVec 128} {t u : Vector Byte 16} (hT : TabOk T t) (hU : TabOk U u) (x : BitVec 128)
    {i k : Nat} (hi : i < 4) (hk : k < 4) :
    vbyte (affV T U x) (4 * i + (3 - k)) = aff t u ((vword x i).extractLsb' (8 * k) 8) := by
  rw [affV, vbyte_xor', vbyte_look hT _ (by omega), vbyte_look hU _ (by omega), vbyte_vword _ hi hk, vbyte_vword _ hi hk,
    vword_rotV _ _ hi, rot28_nibble _ hk]
  rfl

def sboxV (x : BitVec 128) : BitVec 128 := ofVBytes fun i => VectorCrypto.aesSbox (vbyte x i)

/-! ## Code on vector registers -/

/-- `is` runs from `s`, changes only the registers `ch`, and ends in `P`. -/
def VRun (is : List Instr) (s : State) (ch : List VSR) (P : State → Prop) : Prop :=
  ∃ t, runBlock isa is s = some t ∧ OnlyX s t ∧ (∀ x, x ∉ ch → t.readX x = s.readX x) ∧ P t

theorem VRun.nil {s : State} {ch : List VSR} {P : State → Prop} (h : P s) : VRun [] s ch P :=
  ⟨s, rfl, .refl s, fun _ _ => rfl, h⟩

theorem VRun.imp {is : List Instr} {s : State} {ch ch' : List VSR} {P Q : State → Prop} (h : VRun is s ch P)
    (hc : ∀ x ∈ ch, x ∈ ch') (hq : ∀ t, OnlyX s t → (∀ x, x ∉ ch → t.readX x = s.readX x) → P t → Q t) :
    VRun is s ch' Q := by
  obtain ⟨t, e, o, f, p⟩ := h
  exact ⟨t, e, o, fun x hx => f x fun hm => hx (hc x hm), hq t o f p⟩

theorem VRun.append {a b : List Instr} {s : State} {ch : List VSR} {P Q : State → Prop} (h : VRun a s ch P)
    (k : ∀ t, OnlyX s t → (∀ x, x ∉ ch → t.readX x = s.readX x) → P t → VRun b t ch Q) : VRun (a ++ b) s ch Q := by
  obtain ⟨t, e, o, f, p⟩ := h
  obtain ⟨u, e', o', f', q⟩ := k t o f p
  exact ⟨u, by rw [VG.Interleave.runBlock_append, e, Option.bind_some, e'], o.trans o',
    fun x hx => (f' x hx).trans (f x hx), q⟩

/-- One instruction that writes `v` to `d`. -/
theorem VRun.one {i : Instr} {is : List Instr} {s : State} {ch : List VSR} {d : VSR} {v : BitVec 128} {P : State → Prop}
    (e : exec i s = some (s.writeX d v)) (hd : d ∈ ch) (k : VRun is (s.writeX d v) ch P) : VRun (i :: is) s ch P := by
  obtain ⟨u, e', o', f', q⟩ := k
  exact ⟨u, by rw [runBlock_cons, e, runStep_some, e'], (OnlyX.writeX s d v).trans o',
    fun x hx => (f' x hx).trans (readX_writeX_of_ne _ _ fun h => hx (h ▸ hd)), q⟩

/-- `x` rotates every word by `n`. -/
def Count (n : Nat) (x : BitVec 128) : Prop := ∀ i < 4, (vword x i).toNat % 32 = n

theorem exec_vrl {s : State} {d n c : VReg} {k : Nat} (h : Count k (s.readX (.v c))) :
    exec (vrl d n c) s = some (s.writeX (.v d) (rotV k (s.readX (.v n)))) := by
  show some (s.writeV d (ofVWords fun i => (vword (s.vpr n) i).rotateLeft ((vword (s.vpr c) i).toNat % 32))) = _
  refine congrArg (fun v => some (s.writeV d v)) (ext_vword fun i hi => ?_)
  rw [vword_ofVWords _ hi, vword_rotV _ _ hi, show (vword (s.vpr c) i).toNat % 32 = k from h i hi]
  rfl

theorem exec_perm {s : State} {d n m c : VReg} :
    exec (vperm d n m c) s = some (s.writeX (.v d) (permV (s.readX (.v n)) (s.readX (.v m)) (s.readX (.v c)))) := rfl

theorem exec_sbox {s : State} {d n : VReg} :
    exec (.vop (.sbox d n)) s = some (s.writeX (.v d) (sboxV (s.readX (.v n)))) := rfl

theorem exec_sel {s : State} {d n m c : VReg} :
    exec (vsel d n m c) s = some (s.writeX (.v d) (selV (s.readX (.v n)) (s.readX (.v m)) (s.readX (.v c)))) := rfl

theorem exec_xor {s : State} {d n m : VSR} : exec (vxor d n m) s = some (s.writeX d (s.readX n ^^^ s.readX m)) := rfl

theorem exec_mov {s : State} {d n : VSR} : exec (vmov d n) s = some (s.writeX d (s.readX n)) := by
  show some (s.writeX d (s.readX n ||| s.readX n)) = _
  rw [BitVec.or_self]

/-- Every word of the result is word `e`. -/
def splatV (x : BitVec 128) (e : Nat) : BitVec 128 := ofVWords fun _ => vword x e

theorem exec_splat {s : State} {d n : VReg} {e : Nat} (he : e < 4) :
    exec (.vop (.splat true d n e)) s = some (s.writeX (.v d) (splatV (s.readX (.v n)) e)) := by
  show (VOp.eval s.vpr (.splat true d n e)).map _ = _
  simp only [VOp.eval, ite_true, he, Option.map_some]
  rfl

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

/-! ## Affine maps -/

/-- The temporaries. -/
def tmps : List VSR := [.v .v0, .v .v1, .v .v2]

theorem affine_run {s : State} {lo hi : VReg} (hc : Count 28 (s.readX (.v .v7)))
    (h0 : lo ≠ .v0 ∧ lo ≠ .v1) (h1 : hi ≠ .v0 ∧ hi ≠ .v1) :
    VRun (affine lo hi) s tmps fun t =>
      t.readX (.v .v0) = affV (s.readX (.v lo)) (s.readX (.v hi)) (s.readX (.v .v0)) := by
  refine .one (exec_vrl hc) (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide)
    (.one exec_xor (by decide) (.nil ?_))))
  simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, h0, h1, affV]

/-! ## Tables and counts -/

theorem lxvd2xTbl_ok {s : State} {d : VReg} {a b : Reg} {name : String} {ws : List (BitVec 64)} {k : Nat}
    (ha : a ≠ .r0) (h : s.gpr a = s.syms name) (hb : (s.gpr b).toNat = 16 * k) (hk : 2 * k + 2 ≤ ws.length) :
    exec (.lxvd2xTbl d a b name ws) s = some (s.writeX (.v d) (ws.getD (2 * k) 0 ++ ws.getD (2 * k + 1) 0)) := by
  simp only [exec, h, hb, ha, show 16 * k / 8 = 2 * k by omega, show 16 * k % 8 = 0 by omega, hk, ne_eq,
    not_false_eq_true, and_self, ↓reduceIte]
  rfl

theorem symAddr_run (s : State) {save d : Reg} (h : save ≠ d) (h0 : d ≠ .r0) (name : String) :
    ∃ t, runBlock isa (symAddr save d name) s = some t ∧ Same [save, d] [] s t ∧ t.mem = s.mem ∧
      t.gpr d = t.syms name := by
  let a := s.write save s.lr
  let b : State := { a.write d (a.syms name) with lr := a.unknowns 0, unknowns := fun n => a.unknowns (n + 1) }
  refine ⟨{ b with lr := b.gpr save }, by rw [symAddr, runBlock_cons, exec_mflr, runStep_some, runBlock_cons, exec_adrSym h0, runStep_some,
    runBlock_cons, exec_mtlr, runStep_some, runBlock_nil], ⟨fun r hr => ?_, fun x _ => ?_, rfl, rfl, rfl, ?_, rfl⟩, rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (gpr_write_of_ne a _ hr.2).trans (gpr_write_of_ne s _ hr.1)
  · cases x <;> rfl
  · exact (gpr_write_of_ne a (r := d) (r' := save) (a.syms name) h).trans (gpr_write_self s save _)
  · exact gpr_write_self a d _

/-- Table `k` of `ws`, as `lxvd2xTbl` loads it. -/
abbrev tblv (ws : List (BitVec 64)) (k : Nat) : BitVec 128 := ws.getD (2 * k) 0 ++ ws.getD (2 * k + 1) 0

theorem loadTbls_run {name : String} {ws : List (BitVec 64)} : ∀ (rs : List VReg) (k : Nat) (s : State),
    s.gpr .r10 = s.syms name → 2 * (k + rs.length) ≤ ws.length → 16 * (k + rs.length) < 2 ^ 15 → rs.Nodup →
    ∃ t, runBlock isa (loadTbls name ws k rs) s = some t ∧ Same [.r11] (rs.map .v) s t ∧ t.mem = s.mem ∧
      ∀ i r, rs[i]? = some r → t.readX (.v r) = tblv ws (k + i) := by
  intro rs
  induction rs with
  | nil => exact fun _ s _ _ _ _ => ⟨s, rfl, .refl _ _ s, rfl, fun _ _ h => absurd h (by simp)⟩
  | cons r rs ih =>
    intro k s h10 hl hk hn
    rw [List.length_cons] at hl hk
    obtain ⟨hr, hn⟩ := List.nodup_cons.mp hn
    let b := s.write .r11 (BitVec.ofNat 64 (16 * k))
    let c := b.writeX (.v r) (tblv ws k)
    have ec : exec (.lxvd2xTbl r .r10 .r11 name ws) b = some c :=
      lxvd2xTbl_ok (by decide) ((gpr_write_of_ne _ _ (by decide)).trans h10)
        (by rw [gpr_write_self, BitVec.toNat_ofNat]; omega) (by omega)
    have sc : Same [.r11] [.v r] s c :=
      ((Same.write s _ _).imp (fun _ h => h) nil_sub).trans ((Same.writeX b _ _).imp nil_sub fun _ h => h)
    obtain ⟨t, et, st, mt, vt⟩ := ih (k + 1) c
      ((sc.gpr _ (by decide)).trans (h10.trans (congrFun sc.syms.symm _))) (by omega) (by omega) hn
    refine ⟨t, by rw [loadTbls, runBlock_cons, exec_li (by omega), runStep_some, runBlock_cons, ec, runStep_some, et], ?_,
      mt.trans (OnlyX.writeX b _ _).mem, fun i q hi => ?_⟩
    · exact (sc.imp (fun _ h => h) fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self).trans
        (st.imp (fun _ h => h) fun x hx => List.mem_cons_of_mem _ hx)
    · cases i with
      | zero =>
        obtain rfl : r = q := by simpa using hi
        rw [st.vec _ fun h => ?_]
        · exact readX_writeX_self _ _ _
        · obtain ⟨q, hq, e⟩ := List.mem_map.mp h
          exact hr (VSR.v.inj e ▸ hq)
      | succ i => rw [vt i q (by simpa using hi), show k + 1 + i = k + (i + 1) by omega]

theorem exec_splatImm {s : State} {d : VReg} {n : Int} (h : -16 ≤ n ∧ n < 16) :
    exec (.vop (.splatImm true d n)) s = some (s.writeX (.v d) (ofVWords fun _ => BitVec.ofInt 32 n)) := by
  show (VOp.eval s.vpr (.splatImm true d n)).map _ = _
  simp only [VOp.eval, h, and_self, ite_true, Option.map_some]
  rfl

theorem count_splat {n : Int} {k : Nat} (h : (BitVec.ofInt 32 n).toNat % 32 = k) :
    Count k (ofVWords fun _ => BitVec.ofInt 32 n) := fun i hi => by rw [vword_ofVWords _ hi]; exact h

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

/-- The controls' registers. -/
def ctlRegs : List VSR := [.v .v3, .v .v4, .v .v5, .v .v6]

/-- The controls in their registers. -/
structure Ctls (f : VSR → BitVec 128) : Prop where
  c0 : TabOk (f (.v .v3)) ctl0
  c1 : TabOk (f (.v .v4)) ctl1
  hi : TabOk (f (.v .v5)) ctlHi
  lo : TabOk (f (.v .v6)) ctlLo

theorem Ctls.congr {f g : VSR → BitVec 128} (h : Ctls f) (e : ∀ x ∈ ctlRegs, g x = f x) : Ctls g := by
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

/-! ## The words of four blocks -/

/-- Word `w` of block `e` of group `j`. -/
def lane (f : VSR → BitVec 128) (j e w : Nat) : BitVec 32 := vword (f (xr (4 * j + w))) e

theorem xr_inj : ∀ a < 16, ∀ b < 16, xr a = xr b → a = b := by decide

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
    (ha : a ∉ bch ∧ a ∉ ctlRegs) (hb : b ∉ bch ∧ b ∉ ctlRegs) (hc : c ∉ bch ∧ c ∉ ctlRegs)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    VRun ([vperm .v17 .v0 .v1 .v4, vperm .v0 .v0 .v1 .v3, vperm .v1 .v2 .v16 .v4, vperm .v2 .v2 .v16 .v3,
      vperm .v16 .v17 .v1 .v5, vmov a (.v .v16), vperm .v16 .v0 .v2 .v5, vmov b (.v .v16),
      vperm .v16 .v17 .v1 .v6, vmov c (.v .v16), vperm .v16 .v0 .v2 .v6, vmov d (.v .v16)]) s ([a, b, c, d] ++ bch) fun t =>
      ∀ e < 4, vword (t.readX a) e = rev32 (vword (s.readX (.v (breg e))) 1) ∧
        vword (t.readX b) e = rev32 (vword (s.readX (.v (breg e))) 0) ∧
        vword (t.readX c) e = rev32 (vword (s.readX (.v (breg e))) 3) ∧
        vword (t.readX d) e = rev32 (vword (s.readX (.v (breg e))) 2) := by
  have na : ∀ {x r}, x ∉ bch → .v r ∈ bch → VSR.v r ≠ x := fun h m e => h (e ▸ m)
  have nc : ∀ {x r}, x ∉ ctlRegs → .v r ∈ ctlRegs → VSR.v r ≠ x := fun h m e => h (e ▸ m)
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

theorem xr_bch : ∀ a < 16, xr a ∉ bch ∧ xr a ∉ ctlRegs := by decide

theorem loadGroup_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (off : Nat → Nat) {j : Nat} (hj : j < 4) (s : State)
    (h : Ctls s.readX) (ho : ∀ k < 4, off k < 2 ^ 15)
    (hr : ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (off k)) 16) :
    ∃ t, runBlock isa (loadGroup base off j) s = some t ∧ Same [.r11] (gregs j ++ bch) s t ∧ t.mem = s.mem ∧
      ∀ e < 4, ∀ w < 4, lane t.readX j e w =
        rev32 (s.mem.readW (s.gpr base + BitVec.ofNat 64 (off e) + BitVec.ofNat 64 (4 * w)) 32) := by
  obtain ⟨a, ea, sa, ma, va⟩ := loads_run hb off s ho hr 4 (by decide)
  have ne : ∀ x < 4, ∀ y < 4, x ≠ y → xr (4 * j + x) ≠ xr (4 * j + y) := fun x hx y hy h e =>
    h (by have := xr_inj _ (by omega) _ (by omega) e; omega)
  obtain ⟨b, eb, sb, mb, vb⟩ := (transpose_run (s := a) (h.congr fun x hx => sa.vec x fun hm =>
      (show ∀ x ∈ ctlRegs, x ∉ bch by decide) x hx hm) (xr_bch (4 * j + 0) (by omega)) (xr_bch (4 * j + 1) (by omega))
    (xr_bch (4 * j + 2) (by omega)) (ne 0 (by decide) 1 (by decide) (by decide))
    (ne 0 (by decide) 2 (by decide) (by decide)) (ne 0 (by decide) 3 (by decide) (by decide))
    (ne 1 (by decide) 2 (by decide) (by decide)) (ne 1 (by decide) 3 (by decide) (by decide))
    (ne 2 (by decide) 3 (by decide) (by decide))).same
  refine ⟨b, run_append ea eb, (sa.imp (fun _ h => h) fun _ h => List.mem_append_right _ h).trans
    (sb.imp nil_sub fun _ h => h), mb.trans ma, fun e he w hw => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := vb e he
  have key : ∀ i < 4, rev32 (vword (a.readX (.v (breg e))) (i ^^^ 1)) =
      rev32 (s.mem.readW (s.gpr base + BitVec.ofNat 64 (off e) + BitVec.ofNat 64 (4 * i)) 32) := fun i hi => by
    rw [va e he, vword_load _ _ (xor1_lt hi), xor1_xor1]
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
  · exact h0.trans (key 0 (by decide))
  · exact h1.trans (key 1 (by decide))
  · exact h2.trans (key 2 (by decide))
  · exact h3.trans (key 3 (by decide))

/-! ## And back -/

/-- What `turnGroup` leaves, for the words `z e` of block `e` in order. -/
def Turned (f : VSR → BitVec 128) (z : Nat → Nat → BitVec 32) : Prop :=
  ∀ e < 4, ∀ i < 2, vword (f (.v (if e < 2 then .v2 else .v1))) (2 * i + e % 2) = z e (2 * i + 1) ∧
    vword (f (.v (if e < 2 then .v17 else .v0))) (2 * i + e % 2) = z e (2 * i)

theorem turnGroup_run {s : State} (h : Ctls s.readX) {j : Nat} (hj : j < 4) {w : Nat → Nat}
    (hw : ∀ i < 4, w i < 4) :
    VRun (turnGroup w j) s bch fun t => Turned t.readX fun e i => lane s.readX j e (w i) := by
  have na : ∀ k < 4, ∀ r, .v r ∈ bch → xr (4 * j + k) ≠ .v r := fun k hk r m e => (xr_bch (4 * j + k) (by omega)).1 (e ▸ m)
  refine .one exec_mov (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide)
    (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide)
      (.nil fun e he i hi => ?_))))))))
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, Nat.reduceLT, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceAdd, na _ (hw 1 (by decide)) .v0 (by decide), na _ (hw 2 (by decide)) .v0 (by decide),
      na _ (hw 2 (by decide)) .v1 (by decide), na _ (hw 3 (by decide)) .v0 (by decide),
      na _ (hw 3 (by decide)) .v1 (by decide), na _ (hw 3 (by decide)) .v2 (by decide),
      permHi h.hi _ _ (i := 0) (by decide), permHi h.hi _ _ (i := 1) (by decide), permHi h.hi _ _ (i := 2) (by decide),
      permHi h.hi _ _ (i := 3) (by decide), permLo h.lo _ _ (i := 0) (by decide), permLo h.lo _ _ (i := 1) (by decide),
      permLo h.lo _ _ (i := 2) (by decide), permLo h.lo _ _ (i := 3) (by decide)] <;>
    exact ⟨rfl, rfl⟩

/-- The last `vperm` of a block, from the words it takes of its operands. -/
theorem storePerm {x : BitVec 128} {z : Nat → BitVec 32} {a b c d : BitVec 32} (h3 : b = z 0) (h2 : a = z 1) (h1 : d = z 2)
    (h0 : c = z 3) (x0 : vword x 0 = rev32 a) (x1 : vword x 1 = rev32 b) (x2 : vword x 2 = rev32 c)
    (x3 : vword x 3 = rev32 d) : ∀ i < 4, vword x (i ^^^ 1) = rev32 (z i) := by
  subst h3 h2 h1 h0
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  exacts [x1, x0, x3, x2]

theorem storeBlock_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {off k : Nat} (hk : k < 4) {s : State}
    (h : Ctls s.readX) {z : Nat → Nat → BitVec 32} (hz : Turned s.readX z) (ho : off < 2 ^ 15)
    (hw : InRegions s.wr (s.gpr base + BitVec.ofNat 64 off) 16) :
    ∃ t, runBlock isa (storeBlock base off k) s = some t ∧ Same [.r11] [.v .v16] s t ∧
      Frame [⟨s.gpr base + BitVec.ofNat 64 off, 16⟩] s.mem t.mem ∧
      ∀ i < 4, t.mem.readW (s.gpr base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z k i) := by
  obtain ⟨x, ex, hx⟩ : ∃ x, exec (if k < 2 then vperm .v16 .v2 .v17 (if k = 0 then .v3 else .v4)
      else vperm .v16 .v1 .v0 (if k = 2 then .v3 else .v4)) s = some (s.writeX (.v .v16) x) ∧
      ∀ i < 4, vword x (i ^^^ 1) = rev32 (z k i) := by
    have t0 := hz k hk 0 (by decide)
    have t1 := hz k hk 1 (by decide)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceMod, Nat.reduceAdd, ite_true, ite_false,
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
  · exact fun i hi => (readW_store _ _ _ hi).trans (hx i hi)

/-! ## Several groups -/

/-- The registers of the words of the first `n` groups. -/
def xs (n : Nat) : List VSR := (List.range n).flatMap gregs

theorem xs_succ (n : Nat) : xs (n + 1) = xs n ++ gregs n := by
  simp only [xs, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem gregs_sep : ∀ i < 4, ∀ j < 4, i = j ∨ ∀ x ∈ gregs i, x ∉ gregs j := by decide

theorem gregs_apart : ∀ j < 4, ∀ x ∈ gregs j, x ∉ bch ∧ x ∉ ctlRegs := by decide

theorem mem_gregs (j : Nat) : ∀ w < 4, xr (4 * j + w) ∈ gregs j := fun w hw => by
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl <;> simp [gregs]

theorem ctl_bch : ∀ x ∈ ctlRegs, x ∉ bch := by decide

/-- Block `k` of group `j` at `o` is in the region of the `n` groups. -/
theorem group_in {rs : List Region} {b : Addr} {o n j k : Nat} (h : (∀ i < 4 * n, InRegions rs (b + BitVec.ofNat 64 (o + 16 * i)) 16))
    (hj : j < n) (hk : k < 4) : InRegions rs (b + BitVec.ofNat 64 (blockOff o j k)) 16 := h (4 * j + k) (by omega)

theorem loadGroups_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (o : Nat) (s : State) (h : Ctls s.readX) : ∀ n ≤ 4,
    o + 64 * n ≤ 2 ^ 15 → (∀ i < 4 * n, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (o + 16 * i)) 16) →
    ∃ t, runBlock isa (loadGroups base o n) s = some t ∧ Same [.r11] (xs n ++ bch) s t ∧ t.mem = s.mem ∧
      ∀ j < n, ∀ e < 4, ∀ w < 4, lane t.readX j e w =
        rev32 (s.mem.readW (s.gpr base + BitVec.ofNat 64 (blockOff o j e) + BitVec.ofNat 64 (4 * w)) 32) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨s, rfl, .refl _ _ s, rfl, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn ho hr
    obtain ⟨a, ea, sa, ma, va⟩ := ih (by omega) (by omega) fun i hi => hr i (by omega)
    have r3 : a.gpr base = s.gpr base := sa.gpr _ (by simpa using hb.2)
    have ctl : ∀ x ∈ ctlRegs, x ∉ xs n ++ bch := fun x hx hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hm
        exact (gregs_apart j (by have := List.mem_range.mp hj; omega) x hm).2 hx
      · exact ctl_bch x hx hm
    obtain ⟨b, eb, sb, mb, vb⟩ := loadGroup_run hb (blockOff o n) (j := n) (by omega) a (h.congr fun x hx => sa.vec x (ctl x hx))
      (fun k hk => by unfold blockOff; omega) (fun k hk => by
        rw [r3, sa.rd, sa.wr]; exact group_in hr (by omega) hk)
    refine ⟨b, ?_, (sa.imp (fun _ h => h) fun x hx => ?_).trans (sb.imp (fun _ h => h) fun x hx => ?_), mb.trans ma,
      fun j hj e he w hw => ?_⟩
    · rw [loadGroups, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea eb
    · rw [xs_succ]; simp only [List.mem_append] at hx ⊢
      exact hx.elim (fun h => .inl (.inl h)) .inr
    · rw [xs_succ]; simp only [List.mem_append] at hx ⊢
      exact hx.elim (fun h => .inl (.inr h)) .inr
    · by_cases ej : j = n
      · subst ej; rw [vb e he w hw, ma, r3]
      · rw [lane, sb.vec _ fun hm => ?_]
        · exact va j (by omega) e he w hw
        · have hx := mem_gregs j w hw
          rcases List.mem_append.mp hm with hm | hm
          · exact (gregs_sep j (by omega) n (by omega)).resolve_left ej _ hx hm
          · exact (gregs_apart j (by omega) _ hx).1 hm

theorem storeBlocks_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {o j : Nat} {s : State} (h : Ctls s.readX)
    (ho : o + 64 * j + 64 ≤ 2 ^ 15) (hw : ∀ k < 4, InRegions s.wr (s.gpr base + BitVec.ofNat 64 (blockOff o j k)) 16)
    {z : Nat → Nat → BitVec 32} (hz : Turned s.readX z) : ∀ n ≤ 4,
    ∃ t, runBlock isa ((List.range n).flatMap fun k => storeBlock base (blockOff o j k) k) s = some t ∧
      Same [.r11] [.v .v16] s t ∧ Frame [⟨s.gpr base + BitVec.ofNat 64 (o + 64 * j), 16 * n⟩] s.mem t.mem ∧
      ∀ k < n, ∀ i < 4, t.mem.readW (s.gpr base + BitVec.ofNat 64 (blockOff o j k) + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z k i) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega)
    have r3 : a.gpr base = s.gpr base := sa.gpr _ (by simpa using hb.2)
    have za : Turned a.readX z := fun e he i hi => by
      rw [sa.vec _ (by split <;> decide), sa.vec _ (by split <;> decide)]; exact hz e he i hi
    obtain ⟨b, eb, sb, fb, vb⟩ := storeBlock_run hb (off := blockOff o j n) (k := n) (by omega)
      (h.congr fun x hx => sa.vec x fun hm => by rw [List.mem_singleton.mp hm] at hx; exact absurd hx (by decide)) za
      (by unfold blockOff; omega) (by rw [r3, sa.wr]; exact hw n (by omega))
    rw [r3] at fb vb
    refine ⟨b, ?_, sa.trans sb, ?_, fun k hk i hi => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea eb
    · refine (fa.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans (fb.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega)
      · rw [List.mem_singleton.mp hr, blockOff]; exact VG.Offset.sub _ (by omega) (by omega)
    · by_cases e : k = n
      · subst e; exact vb i hi
      · rw [← va k (by omega) i hi]
        unfold blockOff at fb ⊢
        rw [VG.Offset.add_add]
        exact fb.readW (Region.contains_self _ _) (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide)

theorem storeGroups_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (o : Nat) (w : Nat → Nat) (hw4 : ∀ i < 4, w i < 4) (s : State)
    (h : Ctls s.readX) : ∀ n ≤ 4,
    o + 64 * n ≤ 2 ^ 15 → (∀ i < 4 * n, InRegions s.wr (s.gpr base + BitVec.ofNat 64 (o + 16 * i)) 16) →
    ∃ t, runBlock isa (storeGroups base o w n) s = some t ∧ Same [.r11] bch s t ∧
      Frame [⟨s.gpr base + BitVec.ofNat 64 o, 64 * n⟩] s.mem t.mem ∧
      ∀ j < n, ∀ k < 4, ∀ i < 4,
        t.mem.readW (s.gpr base + BitVec.ofNat 64 (blockOff o j k) + BitVec.ofNat 64 (4 * i)) 32 =
          rev32 (lane s.readX j k (w i)) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn ho hr
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega) (by omega) fun i hi => hr i (by omega)
    have ca := h.congr fun x hx => sa.vec x (ctl_bch x hx)
    obtain ⟨b, eb, sb, mb, zb⟩ := (turnGroup_run ca (j := n) (by omega) (w := w) hw4).same
    have r3 : b.gpr base = s.gpr base := (sb.gpr _ List.not_mem_nil).trans (sa.gpr _ (by simpa using hb.2))
    obtain ⟨c, ec, sc, fc, vc⟩ := storeBlocks_run hb (o := o) (j := n) (ca.congr fun x hx => sb.vec x (ctl_bch x hx))
      (by omega) (fun k hk => by rw [r3, sb.wr, sa.wr]; exact group_in hr (by omega) hk) zb 4 (by decide)
    rw [r3, mb] at fc
    rw [r3] at vc
    refine ⟨c, ?_, sa.trans ((sb.imp nil_sub fun _ h => h).trans (sc.imp (fun _ h => h) (by decide))), ?_,
      fun j hj k hk i hi => ?_⟩
    · rw [storeGroups, List.range_succ (n := n), List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea (run_append eb ec)
    · refine (fa.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans (fc.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega)
      · rw [List.mem_singleton.mp hr]; exact VG.Offset.sub _ (by omega) (by omega)
    · by_cases e : j = n
      · subst e
        rw [vc k hk i hi, lane, sa.vec _ (xr_bch _ (by have := hw4 i hi; omega)).1, lane]
      · rw [← va j (by omega) k hk i hi]
        unfold blockOff
        rw [VG.Offset.add_add]
        exact fc.readW (Region.contains_self _ _) (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide)

end VG.Proof.VBlocks.PPC64LE
