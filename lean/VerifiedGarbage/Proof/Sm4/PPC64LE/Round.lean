module

public import VerifiedGarbage.Impl.Sm4.PPC64LE.Layers
public import VerifiedGarbage.Proof.Framework.PPC64LE.VSR
public import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Proof.Sm4.PPC64LE.SerialSbox
public import VerifiedGarbage.Proof.Sm4.Rounds
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Aes.Vector
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SM4's rounds on PPC64LE's vector registers

Every word of every vector goes through the same round (`Impl/Sm4/PPC64LE/Layers.lean`).
-/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes
open VG.Impl.Sm4.PPC64LE
open VG.Impl.Sm4 (Lin)
open VG.Proof.Sm4.PPC64LE.Serial (aff sbox_affine)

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

/-- Byte `k` of `τ(w)`. -/
theorem tau_byte (w : BitVec 32) {k : Nat} (hk : k < 4) :
    (Spec.Sm4.tau w).extractLsb' (8 * k) 8 = Spec.Sm4.sbox.getD (w.extractLsb' (8 * k) 8).toNat 0 := by
  obtain e : ∀ j, (w >>> (8 * j)).setWidth 8 = w.extractLsb' (8 * j) 8 := fun j => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight, hi]
  unfold Spec.Sm4.tau
  simp only [e]
  obtain h := bytes4 (Spec.Sm4.sbox.getD (w.extractLsb' (8 * 3) 8).toNat 0)
    (Spec.Sm4.sbox.getD (w.extractLsb' (8 * 2) 8).toNat 0) (Spec.Sm4.sbox.getD (w.extractLsb' (8 * 1) 8).toNat 0)
    (Spec.Sm4.sbox.getD (w.extractLsb' (8 * 0) 8).toNat 0)
  rcases k with _ | _ | _ | _ | k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2
  · omega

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

/-- The tables in their registers. -/
structure Tabs (T U V W : BitVec 128) : Prop where
  inLo : TabOk T inLo
  inHi : TabOk U inHi
  outLo : TabOk V outLo
  outHi : TabOk W outHi

def sboxV (x : BitVec 128) : BitVec 128 := ofVBytes fun i => VectorCrypto.aesSbox (vbyte x i)

def tauV (T U V W x : BitVec 128) : BitVec 128 := affV V W (sboxV (affV T U x))

theorem vword_tauV {T U V W : BitVec 128} (h : Tabs T U V W) (x : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (tauV T U V W x) i = Spec.Sm4.tau (vword x i) := by
  refine ext_bytes32 fun k hk => ?_
  rw [← vbyte_vword _ hi hk, tauV, vbyte_affV h.outLo h.outHi _ hi hk, ← vbyte_vword _ hi hk, sboxV,
    vbyte_packed _ (by omega), vbyte_affV h.inLo h.inHi _ hi hk, tau_byte _ hk, Proof.Aes.Vector.sbox_eq, sbox_affine]

/-- `L` or `L'` of `b`, and `a` added, as the code adds them. -/
def linV : Lin → BitVec 128 → BitVec 128 → BitVec 128
  | .enc, a, b => (b ^^^ rotV 24 b) ^^^ ((rotV 2 b ^^^ rotV 10 b) ^^^ (rotV 18 b ^^^ a))
  | .key, a, b => (b ^^^ rotV 23 b) ^^^ (rotV 13 b ^^^ a)

theorem vword_linV (l : Lin) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (linV l a b) i = vword a i ^^^ l.fn (vword b i) := by
  cases l <;> simp only [linV, vword_xor, vword_rotV _ _ hi, Impl.Sm4.Lin.fn, Spec.Sm4.linear, Spec.Sm4.keyLinear] <;> ac_rfl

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

/-! ## A round -/

/-- The rotations' counts, and their registers. -/
def cnt : Lin → List (VReg × Nat)
  | .enc => [(.v7, 28), (.v8, 2), (.v9, 10), (.v10, 18), (.v11, 24)]
  | .key => [(.v7, 28), (.v8, 13), (.v9, 23)]

/-- The registers a round only reads. -/
structure Regs (l : Lin) (f : VSR → BitVec 128) : Prop where
  tabs : Tabs (f (.v .v12)) (f (.v .v13)) (f (.v .v14)) (f (.v .v15))
  counts : ∀ p ∈ cnt l, Count p.2 (f (.v p.1))

/-- The temporaries. -/
def tmps : List VSR := [.v .v0, .v .v1, .v .v2]

/-- The registers of `Regs`. -/
def consts : List VSR :=
  [.v .v3, .v .v4, .v .v5, .v .v6, .v .v7, .v .v8, .v .v9, .v .v10, .v .v11, .v .v12, .v .v13, .v .v14, .v .v15]

theorem Regs.congr {l : Lin} {f g : VSR → BitVec 128} (h : Regs l f) (e : ∀ x ∈ consts, g x = f x) : Regs l g := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [e _ (by decide), e _ (by decide), e _ (by decide), e _ (by decide)]; exact h.tabs
  · rw [e _ ?_]
    · exact h.counts p hp
    · cases l <;> (simp only [cnt, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl) <;>
        decide

theorem affine_run {s : State} {lo hi : VReg} (hc : Count 28 (s.readX (.v .v7)))
    (h0 : lo ≠ .v0 ∧ lo ≠ .v1) (h1 : hi ≠ .v0 ∧ hi ≠ .v1) :
    VRun (affine lo hi) s tmps fun t =>
      t.readX (.v .v0) = affV (s.readX (.v lo)) (s.readX (.v hi)) (s.readX (.v .v0)) := by
  refine .one (exec_vrl hc) (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide)
    (.one exec_xor (by decide) (.nil ?_))))
  simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, h0, h1, affV]

theorem tau_run {l : Lin} {s : State} (h : Regs l s.readX) :
    VRun tau s tmps fun t => ∀ i < 4, vword (t.readX (.v .v0)) i = Spec.Sm4.tau (vword (s.readX (.v .v0)) i) := by
  have hc : Count 28 (s.readX (.v .v7)) := h.counts (.v7, 28) (by cases l <;> decide)
  rw [tau, List.append_assoc]
  refine .append (affine_run hc (by decide) (by decide)) fun t _ f e => .one exec_sbox (by decide) ?_
  have g : ∀ x ∈ consts, (t.writeX (.v .v0) (sboxV (t.readX (.v .v0)))).readX x = s.readX x := fun x hx =>
    (readX_writeX_of_ne _ _ fun h => by subst h; exact absurd hx (by decide)).trans
      (f x fun h => absurd hx ((show ∀ x ∈ tmps, x ∉ consts by decide) x h))
  refine (affine_run (by rw [g _ (by decide)]; exact hc) (by decide) (by decide)).imp (fun _ h => h) fun u _ _ e' i hi => ?_
  rw [e', readX_writeX_self, g _ (by decide), g _ (by decide), e]
  exact vword_tauV h.tabs _ hi

theorem lin_run {l : Lin} {s : State} (h : Regs l s.readX) {a : VSR} (ha : a ∉ tmps) :
    VRun (lin l a) s (a :: tmps) fun t => t.readX a = linV l (s.readX a) (s.readX (.v .v0)) := by
  have h0 : a ≠ .v .v0 := fun e => ha (e ▸ by decide)
  have h1 : a ≠ .v .v1 := fun e => ha (e ▸ by decide)
  have h2 : a ≠ .v .v2 := fun e => ha (e ▸ by decide)
  have m0 : VSR.v .v0 ∈ a :: tmps := List.mem_cons_of_mem _ (by decide)
  have m1 : VSR.v .v1 ∈ a :: tmps := List.mem_cons_of_mem _ (by decide)
  have m2 : VSR.v .v2 ∈ a :: tmps := List.mem_cons_of_mem _ (by decide)
  have rd : ∀ (u : State) (d : VSR) (v : BitVec 128) (r : VReg) (k : Nat), Count k (u.readX (.v r)) → .v r ≠ d →
      Count k ((u.writeX d v).readX (.v r)) := fun u d v r k h e => by rw [readX_writeX_of_ne _ _ e]; exact h
  cases l
  · have c8 := h.counts (.v8, 2) (by decide)
    have c9 := h.counts (.v9, 10) (by decide)
    have c10 := h.counts (.v10, 18) (by decide)
    have c11 := h.counts (.v11, 24) (by decide)
    refine .one (exec_vrl c8) m1 (.one (exec_vrl (k := 10) ?_) m2 (.one exec_xor m1
      (.one (exec_vrl (k := 18) ?_) m2 (.one exec_xor m2 (.one exec_xor m1 (.one (exec_vrl (k := 24) ?_) m2
        (.one exec_xor m0 (.one exec_xor List.mem_cons_self (.nil ?_)))))))))
    · exact rd _ _ _ _ _ c9 (by decide)
    · exact rd _ _ _ _ _ (rd _ _ _ _ _ (rd _ _ _ _ _ c10 (by decide)) (by decide)) (by decide)
    · exact rd _ _ _ _ _ (rd _ _ _ _ _ (rd _ _ _ _ _ (rd _ _ _ _ _ (rd _ _ _ _ _ (rd _ _ _ _ _ c11 (by decide))
        (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
    · simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, h0, h1, h2, linV]
  · have c8 := h.counts (.v8, 13) (by decide)
    have c9 := h.counts (.v9, 23) (by decide)
    refine .one (exec_vrl c8) m1 (.one (exec_vrl (k := 23) ?_) m2 (.one exec_xor m1
      (.one exec_xor m0 (.one exec_xor List.mem_cons_self (.nil ?_)))))
    · exact rd _ _ _ _ _ c9 (by decide)
    · simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, h0, h1, h2, linV]

theorem vround_run {l : Lin} {s : State} (h : Regs l s.readX) {a b c d : VSR} (ha : a ∉ tmps) (hc : c ∉ tmps)
    (hd : d ∉ tmps) :
    VRun (vround l a b c d) s (a :: tmps) fun t => ∀ i < 4, vword (t.readX a) i =
      vword (s.readX a) i ^^^ l.t (vword (s.readX b) i ^^^ vword (s.readX c) i ^^^ vword (s.readX d) i ^^^
        vword (s.readX (.v .v17)) i) := by
  have sub : ∀ x ∈ tmps, x ∈ a :: tmps := fun x hx => List.mem_cons_of_mem _ hx
  have dj : ∀ x ∈ consts, x ∉ tmps := by decide
  have n0 : ∀ x, x ∉ tmps → x ≠ .v .v0 := fun x hx e => hx (e ▸ by decide)
  have x3 : VRun [vxor (.v .v0) (.v .v17) b, vxor (.v .v0) (.v .v0) c, vxor (.v .v0) (.v .v0) d] s tmps fun t =>
      t.readX (.v .v0) = s.readX (.v .v17) ^^^ s.readX b ^^^ s.readX c ^^^ s.readX d := by
    refine .one exec_xor (by decide) (.one exec_xor (by decide) (.one exec_xor (by decide) (.nil ?_)))
    simp only [readX_writeX, ite_true, n0 c hc, n0 d hd, ite_false]
  rw [vround, List.append_assoc]
  refine .append (x3.imp sub fun t _ f e => And.intro f e) fun t _ _ ⟨f, e⟩ => ?_
  have ht := h.congr fun x hx => f x (dj x hx)
  refine .append ((tau_run ht).imp sub fun t _ f e => And.intro f e) fun u _ _ ⟨f', e'⟩ => ?_
  refine (lin_run (ht.congr fun x hx => f' x (dj x hx)) ha).imp (fun _ h => h) fun v _ _ e'' i hi => ?_
  rw [e'', vword_linV _ _ _ hi, e' i hi, e, f' a ha, f a ha]
  simp only [vword_xor, Impl.Sm4.Lin.t]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  ac_rfl

/-! ## Rounds of the groups -/

/-- Word `w` of block `e` of group `j`. -/
def lane (f : VSR → BitVec 128) (j e w : Nat) : BitVec 32 := vword (f (xr (4 * j + w))) e

/-- The registers of the words of the first `n` groups. -/
def xs (n : Nat) : List VSR := (List.range (4 * n)).map xr

theorem xr_inj : ∀ a < 16, ∀ b < 16, xr a = xr b → a = b := by decide
theorem xr_tmps : ∀ a < 16, xr a ∉ tmps ∧ xr a ∉ consts ∧ xr a ≠ .v .v16 ∧ xr a ≠ .v .v17 := by decide

theorem groupRound_run {l : Lin} {s : State} (h : Regs l s.readX) (i : Nat) {j : Nat} (hj : j < 4) :
    VRun (groupRound l i j) s (xr (4 * j + i % 4) :: tmps) fun t => ∀ e < 4, ∀ w < 4,
      lane t.readX j e w = sround l (vword (s.readX (.v .v17)) e) (i % 4) (lane s.readX j e) w := by
  have m : ∀ k, k % 4 < 4 := fun k => Nat.mod_lt _ (by decide)
  have b : ∀ k, xr (4 * j + k % 4) ∉ tmps := fun k => (xr_tmps _ (by have := m k; omega)).1
  refine (vround_run h (b _) (b _) (b _)).imp (fun _ h => h) fun t _ f e x hx w hw => ?_
  by_cases hi : w = i % 4
  · subst hi
    rw [lane, e x hx]
    simp only [sround, ite_true, lane, Nat.mod_add_mod]
  · rw [lane, f _ ?_]
    · simp only [sround, hi, ite_false, lane]
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact hi (by have := xr_inj _ (by omega) _ (by have := m i; omega) hm; omega)
      · exact (xr_tmps _ (by omega)).1 hm

theorem xs_mem {n k : Nat} (h : k < 4 * n) : xr k ∈ xs n := List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩

theorem xs_not_mem {n k : Nat} (hn : n ≤ 4) (hk : k < 16) (h : 4 * n ≤ k) : xr k ∉ xs n := fun hm => by
  obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
  have hi := List.mem_range.mp hi
  have := xr_inj i (by omega) k hk e
  omega

theorem xs_ne {n : Nat} (hn : n ≤ 4) {x : VSR} (h : x ∈ xs n) :
    x ∉ tmps ∧ x ∉ consts ∧ x ≠ .v .v16 ∧ x ≠ .v .v17 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact xr_tmps i (by have := List.mem_range.mp hi; omega)

/-- The registers that rounds of `n` groups write. -/
def rch (n : Nat) : List VSR := .v .v17 :: (xs n ++ tmps)

theorem rch_consts {n : Nat} (hn : n ≤ 4) {x : VSR} (h : x ∈ consts ∨ x = .v .v16) : x ∉ rch n := fun hm => by
  rcases List.mem_cons.mp hm with rfl | hm
  · rcases h with h | h <;> exact absurd h (by decide)
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨-, a, b, -⟩ := xs_ne hn hm
      exact h.elim a b
    · rcases h with h | rfl
      · exact (show ∀ x ∈ consts, x ∉ tmps by decide) x h hm
      · exact absurd hm (by decide)

theorem rounds1_run {l : Lin} {s : State} (h : Regs l s.readX) (i : Nat) : ∀ n ≤ 4,
    VRun (rounds1 n l i) s (xs n ++ tmps) fun t => ∀ j < n, ∀ e < 4, ∀ w < 4,
      lane t.readX j e w = sround l (vword (s.readX (.v .v17)) e) (i % 4) (lane s.readX j e) w := by
  intro n
  induction n with
  | zero => exact fun _ => .nil fun _ h => absurd h (by omega)
  | succ n ih =>
    intro hn
    have hi : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have er : rounds1 (n + 1) l i = rounds1 n l i ++ groupRound l i n := by
      simp only [rounds1, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [er]
    refine .append ((ih (by omega)).imp (ch' := xs (n + 1) ++ tmps) (fun x hx => ?_) fun t _ f p => And.intro f p) fun t _ _ ⟨f, p⟩ => ?_
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact List.mem_append_left _ (xs_mem (by have := List.mem_range.mp hk; omega))
      · exact List.mem_append_right _ hx
    · have fk : ∀ k < 16, 4 * n ≤ k → t.readX (xr k) = s.readX (xr k) := fun k hk h4 => f _ fun hm =>
        (List.mem_append.mp hm).elim (xs_not_mem (by omega) hk h4) (xr_tmps k hk).1
      have ft : ∀ x, x ∈ consts ∨ x = .v .v17 → t.readX x = s.readX x := fun x hx => f x fun hm =>
        (List.mem_append.mp hm).elim (fun hm => hx.elim (xs_ne (by omega) hm).2.1 (xs_ne (by omega) hm).2.2.2)
          (fun hm => hx.elim (fun h => (show ∀ x ∈ consts, x ∉ tmps by decide) x h hm)
            fun h => by subst h; exact absurd hm (by decide))
      refine (groupRound_run (h.congr fun x hx => ft x (.inl hx)) i (show n < 4 by omega)).imp (fun x hx => ?_)
        fun u _ g q j hj e he w hw => ?_
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_append_left _ (xs_mem (by omega))
        · exact List.mem_append_right _ hx
      · by_cases hjn : j = n
        · subst hjn
          rw [q e he w hw, ft _ (.inr rfl)]
          have hl : ∀ w < 4, lane t.readX j e w = lane s.readX j e w := fun w hw => by
            rw [lane, fk _ (by omega) (by omega), lane]
          simp only [sround, hl _ hi, hl _ (Nat.mod_lt _ (by decide)), hl w hw]
        · rw [← p j (by omega) e he w hw, lane, g _ ?_, lane]
          intro hm
          rcases List.mem_cons.mp hm with hm | hm
          · have := xr_inj _ (by omega) _ (by omega) hm; omega
          · exact (xr_tmps _ (by omega)).1 hm

theorem sround_congr (l : Lin) (k : BitVec 32) {a : Nat} {x y : Nat → BitVec 32} (ha : a < 4) (h : ∀ j < 4, x j = y j) :
    ∀ w < 4, sround l k a x w = sround l k a y w := by
  intro w hw
  have m : ∀ k, k % 4 < 4 := fun k => Nat.mod_lt _ (by decide)
  simp only [sround, h a ha, h _ (m _), h w hw]

theorem quad_congr (l : Impl.Sm4.Lin) (K : Nat → BitVec 32) (m : Nat) {x y : Nat → BitVec 32} (h : ∀ j < 4, x j = y j) :
    ∀ w < 4, Proof.Sm4.quad l K m x w = Proof.Sm4.quad l K m y w :=
  sround_congr l _ (by decide) (sround_congr l _ (by decide) (sround_congr l _ (by decide) (sround_congr l _ (by decide) h)))

theorem quads_congr (l : Impl.Sm4.Lin) (K : Nat → BitVec 32) {x y : Nat → BitVec 32} (h : ∀ j < 4, x j = y j) :
    ∀ n, ∀ w < 4, Proof.Sm4.quads l K n x w = Proof.Sm4.quads l K n y w
  | 0 => h
  | n + 1 => quad_congr l K n (quads_congr l K h n)

theorem outBlock_congr {x y : Nat → BitVec 32} (h : ∀ w < 4, x w = y w) : Proof.Sm4.outBlock x = Proof.Sm4.outBlock y := by
  simp only [Proof.Sm4.outBlock, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- A round with its key from a word of `v16`. -/
theorem splatRound_run {l : Lin} {n : Nat} (hn : n ≤ 4) {s : State} (h : Regs l s.readX) (i : Nat) {e : Nat} (he : e < 4) :
    VRun (([.vop (.splat true .v17 .v16 e)] : List Instr) ++ rounds1 n l i) s (rch n) fun t => ∀ j < n, ∀ b < 4, ∀ w < 4,
      lane t.readX j b w = sround l (vword (s.readX (.v .v16)) e) (i % 4) (lane s.readX j b) w := by
  refine .one (exec_splat he) List.mem_cons_self ?_
  have c : ∀ x, x ≠ .v .v17 → (s.writeX (.v .v17) (splatV (s.readX (.v .v16)) e)).readX x = s.readX x :=
    fun x hx => readX_writeX_of_ne _ _ hx
  refine (rounds1_run (h.congr fun x hx => c x fun h => by subst h; exact absurd hx (by decide)) i n hn).imp
    (fun x hx => List.mem_cons_of_mem _ hx) fun t _ _ p j hj b hb w hw => ?_
  have es : vword (splatV (s.readX (.v .v16)) e) b = vword (s.readX (.v .v16)) e := vword_ofVWords _ hb
  rw [p j hj b hb w hw, readX_writeX_self, es]
  exact sround_congr l _ (Nat.mod_lt _ (by decide)) (fun w hw => by
    rw [lane, c _ (xr_tmps _ (by omega)).2.2.2, lane]) w hw

theorem rounds4_run {l : Lin} {n : Nat} (hn : n ≤ 4) {s : State} (h : Regs l s.readX) {e : Nat → Nat} (he : ∀ i < 4, e i < 4)
    {K : Nat → BitVec 32} {m : Nat} (hK : ∀ i < 4, K (4 * m + i) = vword (s.readX (.v .v16)) (e i)) :
    VRun (rounds4 n l e) s (rch n) fun t => ∀ j < n, ∀ b < 4, ∀ w < 4,
      lane t.readX j b w = Proof.Sm4.quad l K m (lane s.readX j b) w := by
  have e4 : rounds4 n l e = ([.vop (.splat true .v17 .v16 (e 0))] ++ rounds1 n l 0) ++
      (([.vop (.splat true .v17 .v16 (e 1))] ++ rounds1 n l 1) ++ (([.vop (.splat true .v17 .v16 (e 2))] ++ rounds1 n l 2) ++
        ([.vop (.splat true .v17 .v16 (e 3))] ++ rounds1 n l 3))) := by
    simp only [rounds4, show List.range 4 = [0, 1, 2, 3] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [e4]
  refine .append ((splatRound_run hn h 0 (he 0 (by decide))).imp (fun _ h => h) fun t _ f p => And.intro f p) fun t _ _ ⟨f, p⟩ => ?_
  have h1 := h.congr fun x hx => f x (rch_consts hn (.inl hx))
  have k1 := f _ (rch_consts hn (.inr rfl))
  refine .append ((splatRound_run hn h1 1 (he 1 (by decide))).imp (fun _ h => h) fun t _ f p => And.intro f p) fun u _ _ ⟨g, q⟩ => ?_
  have h2 := h1.congr fun x hx => g x (rch_consts hn (.inl hx))
  have k2 := (g _ (rch_consts hn (.inr rfl))).trans k1
  refine .append ((splatRound_run hn h2 2 (he 2 (by decide))).imp (fun _ h => h) fun t _ f p => And.intro f p) fun v _ _ ⟨o, r⟩ => ?_
  have h3 := h2.congr fun x hx => o x (rch_consts hn (.inl hx))
  have k3 := (o _ (rch_consts hn (.inr rfl))).trans k2
  refine (splatRound_run hn h3 3 (he 3 (by decide))).imp (fun _ h => h) fun z _ _ y j hj b hb w hw => ?_
  rw [y j hj b hb w hw, k3, ← hK 3 (by decide)]
  refine sround_congr l _ (by decide) (fun w hw => (r j hj b hb w hw).trans ?_) w hw
  rw [k2, ← hK 2 (by decide)]
  refine sround_congr l _ (by decide) (fun w hw => (q j hj b hb w hw).trans ?_) w hw
  rw [k1, ← hK 1 (by decide)]
  refine sround_congr l _ (by decide) (fun w hw => (p j hj b hb w hw).trans ?_) w hw
  rw [← hK 0 (by decide)]
  rfl

end VG.Proof.Sm4.PPC64LE
