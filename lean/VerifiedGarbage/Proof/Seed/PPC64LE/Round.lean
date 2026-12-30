module

-- separate module: the proof of the block functions is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Impl.Seed.PPC64LE.Layers
public import VerifiedGarbage.Proof.Framework.PPC64LE.VSR
public import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Proof.Seed.G
public import VerifiedGarbage.Proof.Seed.PPC64LE.SerialSbox
public import VerifiedGarbage.Proof.Seed.Rounds
public import VerifiedGarbage.Proof.VBlocks.PPC64LE.Blocks
import VerifiedGarbage.Proof.Aes.Vector
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector

/-!
# SEED's rounds on PPC64LE's vector registers

Every word of every vector goes through the same `G` (`gV_run`) and the same
round (`rounds1_run`, `Impl/Seed/PPC64LE/Layers.lean`).
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.Seed.PPC64LE
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE
open VG.Proof.Seed.PPC64LE.Serial (s0_affine s1_affine)

/-! ## The values -/

/-- Every word is `w`. -/
def Const (w : BitVec 32) (x : BitVec 128) : Prop := ∀ i < 4, vword x i = w

def selV (n m c : BitVec 128) : BitVec 128 := (n &&& ~~~c) ||| (m &&& c)

theorem vword_and (x y : BitVec 128) (i : Nat) : vword (x &&& y) i = vword x i &&& vword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hj, decide_true, Bool.true_and]

theorem idx_nat : ∀ k < 4, ∀ b < 256,
    ((BitVec.ofNat 8 b &&& ~~~(nibF.extractLsb' (8 * k) 8)) |||
      (maskA.extractLsb' (8 * k) 8 &&& nibF.extractLsb' (8 * k) 8)).toNat % 32 =
      (BitVec.ofNat 8 b &&& 15#8).toNat + (if k % 2 = 0 then 16 else 0) := by decide +kernel

/-- An index: the low nibble, with bit 4 set for `S1`. -/
theorem idx_byte {m f : BitVec 128} (hm : Const maskA m) (hf : Const nibF f) (x : BitVec 128) {i k : Nat} (hi : i < 4)
    (hk : k < 4) : (vbyte (selV x m f) (4 * i + (3 - k))).toNat % 32 =
      ((vword x i).extractLsb' (8 * k) 8 &&& 15#8).toNat + (if k % 2 = 0 then 16 else 0) := by
  have e : vbyte (selV x m f) (4 * i + (3 - k)) =
      ((vbyte x (4 * i + (3 - k))) &&& ~~~(vbyte f (4 * i + (3 - k)))) ||| (vbyte m (4 * i + (3 - k)) &&& vbyte f (4 * i + (3 - k))) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [selV, vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hj,
      decide_true, Bool.true_and, show 8 * (15 - (4 * i + (3 - k))) + j < 128 by omega]
  rw [e, vbyte_vword _ hi hk, vbyte_vword _ hi hk, vbyte_vword _ hi hk, hm i hi, hf i hi]
  have := idx_nat k hk _ ((vword x i).extractLsb' (8 * k) 8).isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The two tables' lookup: `t1` on odd bytes, `t0` on even. -/
theorem vbyte_look2 {T1 T0 c : BitVec 128} {t1 t0 : Vector Byte 16} (h1 : TabOk T1 t1) (h0 : TabOk T0 t0) {i k : Nat} {b : Byte}
    (hi : i < 16) (hc : (vbyte c i).toNat % 32 = (b &&& 15#8).toNat + (if k % 2 = 0 then 16 else 0)) :
    vbyte (permV T1 T0 c) i = (if k % 2 = 0 then t0 else t1).getD (b &&& 15#8).toNat 0 := by
  have l : (b &&& 15#8).toNat < 16 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [permV, vbyte_packed _ hi]
  simp only [hc]
  by_cases hk : k % 2 = 0
  · simp only [hk, ite_true, show ¬ (b &&& 15#8).toNat + 16 < 16 by omega, ite_false, Nat.add_sub_cancel]
    exact h0 _ l
  · simp only [hk, ite_false, Nat.add_zero, l, ite_true]
    exact h1 _ l

/-- The rounds' constants in their registers. -/
structure Regs (f : VSR → BitVec 128) : Prop where
  inLo : TabOk (f (.v .v12)) inLo
  inHi : TabOk (f (.v .v13)) inHi
  out0Lo : TabOk (f (.v .v14)) out0Lo
  out1Lo : TabOk (f (.v .v15)) out1Lo
  out0Hi : TabOk (f (.v .v16)) out0Hi
  out1Hi : TabOk (f (.v .v17)) out1Hi
  nib : Const nibF (f (.v .v9))
  mA : Const maskA (f (.v .v10))
  mB : Const maskB (f (.v .v11))
  c28 : Count 28 (f (.v .v7))
  c24 : Count 24 (f (.v .v8))

/-- The registers of `Regs`. -/
def consts : List VSR :=
  [.v .v7, .v .v8, .v .v9, .v .v10, .v .v11, .v .v12, .v .v13, .v .v14, .v .v15, .v .v16, .v .v17]

theorem Regs.congr {f g : VSR → BitVec 128} (h : Regs f) (e : ∀ x ∈ consts, g x = f x) : Regs g := by
  obtain ⟨a, b, c, d, i, j, k, l, m, n, o⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by decide)] <;> with_reducible assumption

/-- What `sboxes` computes from `y`, the AES S-box's outputs. -/
def outV (f : VSR → BitVec 128) (y : BitVec 128) : BitVec 128 :=
  permV (f (.v .v15)) (f (.v .v14)) (selV y (f (.v .v10)) (f (.v .v9))) ^^^
    permV (f (.v .v17)) (f (.v .v16)) (selV (rotV 28 y) (f (.v .v10)) (f (.v .v9)))

theorem vbyte_outV {f : VSR → BitVec 128} (h : Regs f) (y : BitVec 128) {i k : Nat} (hi : i < 4) (hk : k < 4) :
    vbyte (outV f y) (4 * i + (3 - k)) = aff (if k % 2 = 0 then out0Lo else out1Lo) (if k % 2 = 0 then out0Hi else out1Hi)
      ((vword y i).extractLsb' (8 * k) 8) := by
  rw [outV, vbyte_xor', vbyte_look2 h.out1Lo h.out0Lo (by omega) (idx_byte h.mA h.nib _ hi hk),
    vbyte_look2 h.out1Hi h.out0Hi (by omega) (idx_byte h.mA h.nib _ hi hk), vword_rotV _ _ hi, rot28_nibble _ hk]
  rfl

theorem byteOf_eq (x : BitVec 32) (k : Nat) : x.extractLsb' (8 * k) 8 = byteOf x k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [byteOf, BitVec.getLsbD_ushiftRight, hi]

/-- The S-boxes' outputs. -/
theorem sboxes_byte {f : VSR → BitVec 128} (h : Regs f) (x : BitVec 128) {i k : Nat} (hi : i < 4) (hk : k < 4) :
    (vword (outV f (sboxV (affV (f (.v .v12)) (f (.v .v13)) x))) i).extractLsb' (8 * k) 8 = sOf k (byteOf (vword x i) k) := by
  rw [← vbyte_vword _ hi hk, vbyte_outV h _ hi hk, ← vbyte_vword _ hi hk, sboxV, vbyte_packed _ (by omega),
    vbyte_affV h.inLo h.inHi _ hi hk, Proof.Aes.Vector.sbox_eq, byteOf_eq]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact s0_affine _
  · exact s1_affine _
  · exact s0_affine _
  · exact s1_affine _

/-! ## The masks -/

/-- What `mix` computes. -/
def mixW (y : BitVec 32) : BitVec 32 :=
  ((y &&& maskA) ^^^ (y.rotateLeft 24 &&& maskB)) ^^^
    ((y.rotateLeft 24 &&& maskA) ^^^ ((y.rotateLeft 24).rotateLeft 24 &&& maskB)).rotateLeft 24

theorem rot24 (y : BitVec 32) {i : Nat} (hi : i < 32) : (y.rotateLeft 24).getLsbD i = y.getLsbD ((i + 8) % 32) := by
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h : i < 24
  · simp only [show i < 24 % 32 by omega, ite_true]; exact congrArg _ (by omega)
  · simp only [show ¬ i < 24 % 32 by omega, ite_false, hi, decide_true, Bool.true_and]; exact congrArg _ (by omega)

theorem mask_bits : ∀ a < 4, ∀ t < 8,
    maskA.getLsbD (8 * a + t) = (maskOf (2 * a % 4)).getLsbD t ∧
    maskB.getLsbD (8 * a + t) = (maskOf ((2 * a + 1) % 4)).getLsbD t ∧
    maskA.getLsbD ((8 * a + t + 8) % 32) = (maskOf ((2 * a + 2) % 4)).getLsbD t ∧
    maskB.getLsbD ((8 * a + t + 8) % 32) = (maskOf ((2 * a + 3) % 4)).getLsbD t := by decide

theorem mixW_eq {x y : BitVec 32} (h : ∀ k < 4, y.extractLsb' (8 * k) 8 = sOf k (byteOf x k)) : mixW y = Spec.Seed.g x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain ⟨a, t, ha, ht, rfl⟩ : ∃ a t, a < 4 ∧ t < 8 ∧ i = 8 * a + t := ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  have b : ∀ k < 4, y.getLsbD (8 * k + t) = (sOf k (byteOf x k)).getLsbD t := fun k hk => by
    rw [← h k hk, BitVec.getLsbD_extractLsb']; simp only [ht, decide_true, Bool.true_and]
  obtain ⟨m0, m1, m2, m3⟩ := mask_bits a ha t ht
  have l : ∀ n, n % 32 < 32 := fun n => Nat.mod_lt _ (by decide)
  rw [getLsbD_g x ha ht]
  simp only [mixW, BitVec.getLsbD_xor, BitVec.getLsbD_and, rot24 _ hi, rot24 _ (l _), m0, m1, m2, m3]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl
  · rw [show (8 * 0 + t + 8) % 32 = 8 * 1 + t by omega, show (8 * 1 + t + 8) % 32 = 8 * 2 + t by omega,
      show (8 * 2 + t + 8) % 32 = 8 * 3 + t by omega, b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide)]
    simp only [xor4, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Bool.xor_assoc]
  · rw [show (8 * 1 + t + 8) % 32 = 8 * 2 + t by omega, show (8 * 2 + t + 8) % 32 = 8 * 3 + t by omega,
      show (8 * 3 + t + 8) % 32 = 8 * 0 + t by omega, b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide)]
    simp only [xor4, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  · rw [show (8 * 2 + t + 8) % 32 = 8 * 3 + t by omega, show (8 * 3 + t + 8) % 32 = 8 * 0 + t by omega,
      show (8 * 0 + t + 8) % 32 = 8 * 1 + t by omega, b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide)]
    simp only [xor4, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Bool.xor_assoc, Bool.xor_comm]
  · rw [show (8 * 3 + t + 8) % 32 = 8 * 0 + t by omega, show (8 * 0 + t + 8) % 32 = 8 * 1 + t by omega,
      show (8 * 1 + t + 8) % 32 = 8 * 2 + t by omega, b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide)]
    simp only [xor4, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-! ## G -/

theorem exec_vand {s : State} {d n m : VReg} :
    exec (vand d n m) s = some (s.writeX (.v d) (s.readX (.v n) &&& s.readX (.v m))) := rfl

theorem exec_vadd {s : State} {d n m : VReg} :
    exec (vadd d n m) s = some (s.writeX (.v d) (addV (s.readX (.v n)) (s.readX (.v m)))) := rfl

theorem exec_sel {s : State} {d n m c : VReg} :
    exec (vsel d n m c) s = some (s.writeX (.v d) (selV (s.readX (.v n)) (s.readX (.v m)) (s.readX (.v c)))) := rfl

theorem consts_tmps : ∀ x ∈ consts, x ∉ tmps := by decide

/-- A constant's register after a write to a temporary. -/
theorem rd_tmp {s : State} {d : VSR} {v : BitVec 128} {r : VSR} (hr : r ∈ consts) (hd : d ∈ tmps) :
    (s.writeX d v).readX r = s.readX r :=
  readX_writeX_of_ne _ _ fun e => consts_tmps r hr (e ▸ hd)

theorem sboxes_run {s : State} (h : Regs s.readX) : VRun sboxes s tmps fun t =>
    t.readX (.v .v0) = outV s.readX (sboxV (affV (s.readX (.v .v12)) (s.readX (.v .v13)) (s.readX (.v .v0)))) := by
  refine .append (affine_run h.c28 (by decide) (by decide)) fun t _ f e => ?_
  have c : Regs t.readX := h.congr fun x hx => f x (consts_tmps x hx)
  refine .one exec_sbox (by decide) (.one (exec_vrl (k := 28) ?_) (by decide) (.one exec_sel (by decide)
    (.one exec_sel (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_xor (by decide) (.nil ?_)))))))
  · rw [rd_tmp (by decide) (by decide)]; exact c.c28
  · simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, e, outV, f (.v .v9) (by decide), f (.v .v10) (by decide),
      f (.v .v14) (by decide), f (.v .v15) (by decide), f (.v .v16) (by decide), f (.v .v17) (by decide)]

theorem mix_run {s : State} (h : Regs s.readX) : VRun mix s tmps fun t =>
    ∀ i < 4, vword (t.readX (.v .v0)) i = mixW (vword (s.readX (.v .v0)) i) := by
  have k : ∀ {u : State} {d : VSR} {v : BitVec 128}, Count 24 (u.readX (.v .v8)) → d ∈ tmps →
      Count 24 ((u.writeX d v).readX (.v .v8)) := fun h hd => by rw [rd_tmp (by decide) hd]; exact h
  have k0 := h.c24
  refine .one (exec_vrl k0) (by decide) (.one exec_vand (by decide) (.one exec_vand (by decide) (.one exec_xor (by decide)
    (.one (exec_vrl (k := 24) ?_) (by decide) (.one exec_vand (by decide) (.one exec_vand (by decide) (.one exec_xor (by decide)
      (.one (exec_vrl (k := 24) ?_) (by decide) (.one exec_xor (by decide) (.nil fun i hi => ?_))))))))))
  · exact k (k (k (k k0 (by decide)) (by decide)) (by decide)) (by decide)
  · exact k (k (k (k (k (k (k (k k0 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  · simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, vword_xor, vword_and, vword_rotV _ _ hi, h.mA i hi,
      h.mB i hi, mixW]

theorem gV_run {s : State} (h : Regs s.readX) : VRun gV s tmps fun t =>
    ∀ i < 4, vword (t.readX (.v .v0)) i = Spec.Seed.g (vword (s.readX (.v .v0)) i) := by
  refine .append (sboxes_run h) fun t _ f e => ?_
  refine (mix_run (h.congr fun x hx => f x (consts_tmps x hx))).imp (fun _ h => h) fun u _ _ e' i hi => ?_
  rw [e' i hi, e]
  exact mixW_eq fun k hk => sboxes_byte h _ hi hk

/-! ## A round -/

/-- The registers a round writes, but for its words. -/
def rtmps : List VSR := [.v .v0, .v .v1, .v .v2, .v .v5, .v .v6]

theorem tmps_sub : ∀ x ∈ tmps, x ∈ rtmps := by decide

/-- A word's register: none that a round uses otherwise. -/
def Word (x : VSR) : Prop := x ∉ rtmps ∧ x ∉ consts ∧ x ≠ .v .v3 ∧ x ≠ .v .v4

instance (x : VSR) : Decidable (Word x) := by unfold Word; infer_instance

theorem Word.ne {x : VSR} (h : Word x) : x ≠ .v .v0 ∧ x ≠ .v .v5 ∧ x ≠ .v .v6 :=
  ⟨fun e => h.1 (e ▸ by decide), fun e => h.1 (e ▸ by decide), fun e => h.1 (e ▸ by decide)⟩

theorem vround_run {s : State} (h : Regs s.readX) {l0 l1 r0 r1 : VSR} (a0 : Word l0) (a1 : Word l1) (b0 : Word r0)
    (b1 : Word r1) (h01 : l0 ≠ l1) (h02 : l0 ≠ r0) (h03 : l0 ≠ r1) (h12 : l1 ≠ r0) (h13 : l1 ≠ r1) (h23 : r0 ≠ r1) :
    VRun (vround l0 l1 r0 r1) s ([l0, l1, r0, r1] ++ rtmps) fun t => ∀ i < 4,
      (vword (t.readX l0) i, vword (t.readX l1) i, vword (t.readX r0) i, vword (t.readX r1) i) =
        Spec.Seed.round (vword (s.readX (.v .v3)) i, vword (s.readX (.v .v4)) i)
          (vword (s.readX l0) i, vword (s.readX l1) i, vword (s.readX r0) i, vword (s.readX r1) i) := by
  have T : ∀ x ∈ rtmps, x ∈ [l0, l1, r0, r1] ++ rtmps := fun x h => List.mem_append_right _ h
  have G : ∀ x ∈ tmps, x ∈ [l0, l1, r0, r1] ++ rtmps := fun x h => T x (tmps_sub x h)
  have nt : ∀ x ∈ consts, x ∉ rtmps := by decide
  have ntt : ∀ {x}, x ∉ rtmps → x ∉ tmps := fun h k => h (tmps_sub _ k)
  obtain ⟨p0, p1, p2⟩ := a0.ne
  obtain ⟨q0, q1, q2⟩ := a1.ne
  obtain ⟨u0, u1, u2⟩ := b0.ne
  obtain ⟨w0, w1, w2⟩ := b1.ne
  rw [vround, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  have A : VRun [vxor (.v .v5) r0 (.v .v3), vxor (.v .v0) (.v .v5) r1, vxor (.v .v0) (.v .v0) (.v .v4)] s
      ([l0, l1, r0, r1] ++ rtmps) fun t => (∀ x, x ∉ rtmps → t.readX x = s.readX x) ∧
        t.readX (.v .v5) = s.readX r0 ^^^ s.readX (.v .v3) ∧
        t.readX (.v .v0) = (s.readX r0 ^^^ s.readX (.v .v3)) ^^^ s.readX r1 ^^^ s.readX (.v .v4) := by
    have : VRun [vxor (.v .v5) r0 (.v .v3), vxor (.v .v0) (.v .v5) r1, vxor (.v .v0) (.v .v0) (.v .v4)] s
        rtmps fun t => t.readX (.v .v5) = s.readX r0 ^^^ s.readX (.v .v3) ∧
        t.readX (.v .v0) = (s.readX r0 ^^^ s.readX (.v .v3)) ^^^ s.readX r1 ^^^ s.readX (.v .v4) := by
      refine .one exec_xor (by decide) (.one exec_xor (by decide) (.one exec_xor (by decide) (.nil ?_)))
      simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, w1, and_self]
    exact this.imp T fun t _ f p => ⟨f, p⟩
  refine .append A fun t _ _ ⟨ft, t5, t0⟩ => ?_
  have ht := h.congr fun x hx => ft x (nt x hx)
  refine .append ((gV_run ht).imp G fun u _ f p => And.intro f p) fun u _ _ ⟨fu, uc⟩ => ?_
  have hu := ht.congr fun x hx => fu x (consts_tmps x hx)
  have B : VRun [vmov (.v .v6) (.v .v0), vadd .v0 .v0 .v5] u ([l0, l1, r0, r1] ++ rtmps) fun v =>
      (∀ x, x ∉ rtmps → v.readX x = u.readX x) ∧ v.readX (.v .v5) = u.readX (.v .v5) ∧ v.readX (.v .v6) = u.readX (.v .v0) ∧
        v.readX (.v .v0) = addV (u.readX (.v .v0)) (u.readX (.v .v5)) := by
    have : VRun [vmov (.v .v6) (.v .v0), vadd .v0 .v0 .v5] u rtmps fun v => v.readX (.v .v5) = u.readX (.v .v5) ∧
        v.readX (.v .v6) = u.readX (.v .v0) ∧ v.readX (.v .v0) = addV (u.readX (.v .v0)) (u.readX (.v .v5)) := by
      refine .one exec_mov (by decide) (.one exec_vadd (by decide) (.nil ?_))
      simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, and_self]
    exact this.imp T fun t _ f p => ⟨f, p⟩
  refine .append B fun v _ _ ⟨fv, v5, v6, v0⟩ => ?_
  have hv := hu.congr fun x hx => fv x (nt x hx)
  refine .append ((gV_run hv).imp G fun u _ f p => And.intro f p) fun w _ _ ⟨fw, wd⟩ => ?_
  have hw := hv.congr fun x hx => fw x (consts_tmps x hx)
  have C : VRun [vmov (.v .v5) (.v .v0), vadd .v0 .v0 .v6] w ([l0, l1, r0, r1] ++ rtmps) fun v =>
      (∀ x, x ∉ rtmps → v.readX x = w.readX x) ∧ v.readX (.v .v5) = w.readX (.v .v0) ∧
        v.readX (.v .v0) = addV (w.readX (.v .v0)) (w.readX (.v .v6)) := by
    have : VRun [vmov (.v .v5) (.v .v0), vadd .v0 .v0 .v6] w rtmps fun v => v.readX (.v .v5) = w.readX (.v .v0) ∧
        v.readX (.v .v0) = addV (w.readX (.v .v0)) (w.readX (.v .v6)) := by
      refine .one exec_mov (by decide) (.one exec_vadd (by decide) (.nil ?_))
      simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, and_self]
    exact this.imp T fun t _ f p => ⟨f, p⟩
  refine .append C fun y _ _ ⟨fy, y5, y0⟩ => ?_
  have hy := hw.congr fun x hx => fy x (nt x hx)
  refine .append ((gV_run hy).imp G fun u _ f p => And.intro f p) fun z _ _ ⟨fz, ze⟩ => ?_
  have keep : ∀ x, x ∉ rtmps → z.readX x = s.readX x := fun x hx => by
    rw [fz x (ntt hx), fy x hx, fw x (ntt hx), fv x hx, fu x (ntt hx), ft x hx]
  refine .one exec_vadd (T _ (by decide)) (.one exec_xor (T _ (by decide)) (.one exec_xor (T _ (by decide))
    (.one exec_mov (by simp) (.one exec_mov (by simp) (.one exec_mov (by simp) (.one exec_mov (by simp)
      (.nil fun i hi => ?_)))))))
  have e5 : ∀ x ∈ [VSR.v .v5, .v .v6], x ∉ tmps := by decide
  have va : vword (t.readX (.v .v5)) i = vword (s.readX r0) i ^^^ vword (s.readX (.v .v3)) i := by rw [t5, vword_xor]
  have vc : vword (u.readX (.v .v0)) i = Spec.Seed.g ((vword (s.readX r0) i ^^^ vword (s.readX (.v .v3)) i) ^^^
      (vword (s.readX r1) i ^^^ vword (s.readX (.v .v4)) i)) := by
    rw [uc i hi, t0, vword_xor, vword_xor, vword_xor, BitVec.xor_assoc (vword (s.readX r0) i ^^^ vword (s.readX (.v .v3)) i)]
  have vd : vword (w.readX (.v .v0)) i = Spec.Seed.g (vword (u.readX (.v .v0)) i +
      (vword (s.readX r0) i ^^^ vword (s.readX (.v .v3)) i)) := by
    rw [wd i hi, v0, vword_addV _ _ hi, fu (.v .v5) (e5 _ (by decide)), va]
  have ve : vword (z.readX (.v .v0)) i = Spec.Seed.g (vword (w.readX (.v .v0)) i + vword (u.readX (.v .v0)) i) := by
    rw [ze i hi, y0, vword_addV _ _ hi, fw (.v .v6) (e5 _ (by decide)), v6]
  have z5 : z.readX (.v .v5) = w.readX (.v .v0) := (fz _ (e5 _ (by decide))).trans y5
  simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, p0, p1, q0, q1, u0, u1, w0, w1, h01, h02, h03, h12,
    h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23, Ne.symm p0, Ne.symm p1, Ne.symm q0,
    Ne.symm q1, Ne.symm u0, vword_xor, vword_addV _ _ hi, keep _ a0.1, keep _ a1.1, keep _ b0.1, keep _ b1.1, z5]
  simp only [Spec.Seed.round, Spec.Seed.f, ← vc, ← vd, ← ve, BitVec.xor_comm]

/-! ## A round of the groups -/

/-- The state of block `e` of group `j`. -/
def quadOf (f : VSR → BitVec 128) (j e : Nat) : Quad := (lane f j e 0, lane f j e 1, lane f j e 2, lane f j e 3)

theorem quadOf_congr {f g : VSR → BitVec 128} {j : Nat} (h : ∀ x ∈ gregs j, f x = g x) (e : Nat) : quadOf f j e = quadOf g j e := by
  simp only [quadOf, lane, h (xr (4 * j + 0)) (by simp [gregs]), h (xr (4 * j + 1)) (by simp [gregs]),
    h (xr (4 * j + 2)) (by simp [gregs]), h (xr (4 * j + 3)) (by simp [gregs])]

theorem xr_word : ∀ a < 16, Word (xr a) := by decide

theorem gregs_word : ∀ j < 4, ∀ x ∈ gregs j, Word x := by decide

theorem groupRound_run {s : State} (h : Regs s.readX) {j : Nat} (hj : j < 4) :
    VRun (groupRound j) s (gregs j ++ rtmps) fun t => ∀ e < 4, quadOf t.readX j e =
      Spec.Seed.round (vword (s.readX (.v .v3)) e, vword (s.readX (.v .v4)) e) (quadOf s.readX j e) := by
  have ne : ∀ x < 4, ∀ y < 4, x ≠ y → xr (4 * j + x) ≠ xr (4 * j + y) := fun x hx y hy h e =>
    h (by have := xr_inj _ (by omega) _ (by omega) e; omega)
  exact vround_run h (xr_word _ (by omega)) (xr_word _ (by omega)) (xr_word _ (by omega)) (xr_word _ (by omega))
    (ne 0 (by decide) 1 (by decide) (by decide)) (ne 0 (by decide) 2 (by decide) (by decide))
    (ne 0 (by decide) 3 (by decide) (by decide)) (ne 1 (by decide) 2 (by decide) (by decide))
    (ne 1 (by decide) 3 (by decide) (by decide)) (ne 2 (by decide) 3 (by decide) (by decide))

theorem xs_word {n : Nat} (hn : n ≤ 4) {x : VSR} (h : x ∈ xs n) : Word x := by
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp h
  exact gregs_word j (by have := List.mem_range.mp hj; omega) x hx

theorem key_rtmps {x : VSR} (h : x ∈ consts ∨ x = .v .v3 ∨ x = .v .v4) {n : Nat} (hn : n ≤ 4) : x ∉ xs n ++ rtmps := fun hm => by
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨-, a, b, c⟩ := xs_word hn hm
    exact h.elim a fun h => h.elim b c
  · rcases h with h | rfl | rfl
    · exact (show ∀ x ∈ consts, x ∉ rtmps by decide) x h hm
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)

theorem rounds1_run {s : State} (h : Regs s.readX) : ∀ n ≤ 4,
    VRun (rounds1 n) s (xs n ++ rtmps) fun t => ∀ j < n, ∀ e < 4, quadOf t.readX j e =
      Spec.Seed.round (vword (s.readX (.v .v3)) e, vword (s.readX (.v .v4)) e) (quadOf s.readX j e) := by
  intro n
  induction n with
  | zero => exact fun _ => .nil fun _ h => absurd h (by omega)
  | succ n ih =>
    intro hn
    have er : rounds1 (n + 1) = rounds1 n ++ groupRound n := by
      simp only [rounds1, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ex : xs (n + 1) = xs n ++ gregs n := by
      simp only [xs, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [er]
    refine .append ((ih (by omega)).imp (ch' := xs (n + 1) ++ rtmps) (fun x hx => ?_) fun t _ f p => And.intro f p) fun t _ _ ⟨f, p⟩ => ?_
    · rw [ex]; simp only [List.mem_append] at hx ⊢
      exact hx.elim (fun h => .inl (.inl h)) .inr
    · have ft := fun x hx => f x (key_rtmps hx (by omega : n ≤ 4))
      refine (groupRound_run (h.congr fun x hx => ft x (.inl hx)) (show n < 4 by omega)).imp (fun x hx => ?_)
        fun u _ g q j hj e he => ?_
      · rw [ex]; simp only [List.mem_append] at hx ⊢
        exact hx.elim (fun h => .inl (.inr h)) .inr
      · by_cases hjn : j = n
        · subst hjn
          rw [q e he, ft _ (.inr (.inl rfl)), ft _ (.inr (.inr rfl))]
          refine congrArg _ (quadOf_congr (fun x hx => f x fun hm => ?_) e)
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hm
            have := List.mem_range.mp hi
            exact (gregs_sep i (by omega) j (by omega)).resolve_left (by omega) x hm hx
          · exact (gregs_word j (by omega) x hx).1 hm
        · rw [← p j (by omega) e he]
          refine quadOf_congr (fun x hx => g x fun hm => ?_) e
          rcases List.mem_append.mp hm with hm | hm
          · exact (gregs_sep j (by omega) n (by omega)).resolve_left hjn x hx hm
          · exact (gregs_word j (by omega) x hx).1 hm

/-! ## The round key -/

theorem vword_hi (v u : BitVec 64) : vword (v ++ u) 0 = v.extractLsb' 32 32 ∧ vword (v ++ u) 1 = v.extractLsb' 0 32 := by
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [vword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    rw [ite_eq_right (by omega)]
    congr 1; omega

/-- The round key `key` at `r3`, as the words of `v3` and `v4`. -/
theorem roundKey_run {s : State} {stride : Reg} (hs : stride ≠ .r11) {k : BitVec 64}
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .r3) 8) (hk : s.mem.readW (s.gpr .r3) 64 = k) :
    ∃ t, runBlock isa (roundKey stride) s = some t ∧ Same [.r3, .r11] [.v .v3, .v .v4] s t ∧ t.mem = s.mem ∧
      t.gpr .r3 = s.gpr .r3 + s.gpr stride ∧ (∀ i < 4, vword (t.readX (.v .v3)) i = k.extractLsb' 0 32) ∧
      ∀ i < 4, vword (t.readX (.v .v4)) i = k.extractLsb' 32 32 := by
  have z : s.gpr .r3 + BitVec.ofNat 64 0 = s.gpr .r3 := BitVec.add_zero _
  have e1 := exec_load_d (s := s) (t := .r11) (n := .r3) (off := 0) (by decide) (by decide) (by rw [z]; exact hr)
  rw [z, hk] at e1
  let b := s.write .r11 k
  let d := b.write .r3 (b.gpr .r3 + b.gpr stride)
  let v := d.gpr .r11 ++ d.undef (d.unknowns 0) (d.gpr .r11) (d.vpr .v4)
  let e : State := { d.writeV .v4 v with unknowns := fun i => d.unknowns (i + 1) }
  let f := e.writeX (.v .v3) (splatV (e.readX (.v .v4)) 1)
  let g := f.writeX (.v .v4) (splatV (f.readX (.v .v4)) 0)
  have se : Same [.r3, .r11] [.v .v3, .v .v4] s e := by
    refine ⟨fun r hr => ?_, fun y hy => ?_, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (gpr_write_of_ne b _ hr.1).trans (gpr_write_of_ne s _ hr.2)
    · have := (Same.writeX d (.v .v4) v).vec y fun h => hy (List.mem_cons_of_mem _ h)
      exact (by cases y <;> rfl : _ = (d.writeX (.v .v4) v).readX y).trans
        (this.trans ((readX_write b _ _ y).trans (readX_write s _ _ y)))
  have ev : e.readX (.v .v4) = v := readX_writeX_self d (.v .v4) v
  have vv : v = k ++ d.undef (d.unknowns 0) (d.gpr .r11) (d.vpr .v4) := by
    rw [show v = _ ++ _ from rfl, show d.gpr .r11 = k from (gpr_write_of_ne b _ (by decide)).trans (gpr_write_self s _ _)]
  refine ⟨g, ?_, se.trans (((Same.writeX e _ _).imp nil_sub (by decide)).trans ((Same.writeX f _ _).imp nil_sub (by decide))),
    rfl, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [roundKey, runBlock_cons, e1, runStep_some, runBlock_cons, exec_add, runStep_some, runBlock_cons, exec_mtvsrd, runStep_some,
      runBlock_cons, exec_splat (by decide), runStep_some, runBlock_cons, exec_splat (by decide), runStep_some, runBlock_nil]
  · show d.gpr .r3 = _
    rw [gpr_write_self, gpr_write_of_ne s _ (by decide), gpr_write_of_ne s _ hs]
  · rw [show g.readX (.v .v3) = f.readX (.v .v3) from readX_writeX_of_ne _ _ (by decide), readX_writeX_self]
    exact (vword_ofVWords _ hi).trans (by rw [ev, vv]; exact (vword_hi _ _).2)
  · rw [readX_writeX_self]
    exact (vword_ofVWords _ hi).trans (by
      rw [show f.readX (.v .v4) = e.readX (.v .v4) from readX_writeX_of_ne _ _ (by decide), ev, vv]; exact (vword_hi _ _).1)

end VG.Proof.Seed.PPC64LE
