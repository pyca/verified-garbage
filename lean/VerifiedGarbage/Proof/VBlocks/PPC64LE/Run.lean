module

public import VerifiedGarbage.Impl.VBlocks.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.VSR
public import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Proof.VBlocks.PPC64LE.Affine
import VerifiedGarbage.Proof.Framework.Interleave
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
`loadTbls_run`).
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

end VG.Proof.VBlocks.PPC64LE
