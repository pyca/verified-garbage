module

public import VerifiedGarbage.Proof.X448.Arm.Env
public import VerifiedGarbage.Proof.X448.Arm.Save
public import VerifiedGarbage.Spec.X448.Contract
import VerifiedGarbage.Proof.X448.Arm.Restore
import VerifiedGarbage.Proof.X448.Arm.Freeze
import VerifiedGarbage.Proof.X448.Arm.Carry
import VerifiedGarbage.Proof.X448.Bytes
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.X25519.Bytes
public import VerifiedGarbage.Proof.X448.Arm.Field
import VerifiedGarbage.Proof.X448.Arm.BitWrite
public import VerifiedGarbage.Proof.X448.Radix16Bytes
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.X448.Arm.Iter
import VerifiedGarbage.Proof.Framework.AddrArith

/-! ### `X448.Arm.Output`, which this module and modules that import it used -/

section

/-! ### `X448.Arm.Pack`, which only this module used -/

section

/-!
# X448 on ARMv7: encoding a limb

Two byte stores encode each 16-bit limb in little-endian order without
requiring output alignment.
-/

@[expose] public section

namespace VG.Proof.X448.Arm

open VG VG.Arm VG.Impl.X448.Arm VG.Proof.X448.Radix16
open VG.Proof.X25519.Arm (wp_strb wp_mov op2_lsr)

variable {fv : Bool}

def packMem (m : Mem) (p : Addr) (i : Nat) (v : BitVec 32) : Mem :=
  (m.writeW (off p (2 * i)) (v.setWidth 8)).writeW (off p (2 * i + 1)) ((v >>> 8).setWidth 8)

theorem packStep_ok {s : State} {base p : Addr} (hs : Scr s base) {i : Nat} (hi : i < 28)
    (hp : State.addr (s.gpr .r12) = p) (hfit : (s.gpr .r12).toNat + 56 ≤ 2 ^ 32)
    (hw : ∀ j < 2, InRegions s.wr (off p (2 * i + j)) 1) :
    WP isa (.block (packLimb i)) s fun t =>
      t.mem = packMem s.mem p i (word s.mem base (X2 + 4 * i)) ∧ Keeps [.r3] s t := by
  have ea : ∀ j < 2, State.addr (s.gpr .r12 + BitVec.ofNat 32 (2 * i + j)) = off p (2 * i + j) := by
    intro j hj; rw [addr_add (by omega_using [hi, hfit, hj]), hp]
  unfold packLimb
  refine load_ok hs (by simp only [X2, slot]; omega_using [hi]) fun t ht => ?_
  refine wp_strb (a := off p (2 * i)) (by omega_using [hi]) (by rw [ht.other .r12 (by decide)]; exact ea 0 (by decide))
    (by rw [ht.wr]; exact hw 0 (by decide)) fun u hu => ?_
  refine wp_mov (op2_lsr (by decide)) fun v hv => ?_
  refine wp_strb (a := off p (2 * i + 1)) (by omega_using [hi]) (by rw [hv.other .r12 (by decide), hu.gpr, ht.other .r12 (by decide)]; exact ea 1 (by decide))
    (by rw [hv.wr, hu.wr, ht.wr]; exact hw 1 (by decide)) fun w hw' => WP.block_nil ⟨?_, ?_⟩
  · rw [hw'.mem, hv.mem, hu.mem, ht.mem, hv.gpr, hu.gpr, ht.gpr]; rfl
  · exact rest_keeps ((ht.rest (by decide)).trans ((hu.rest _).trans
      ((hv.rest (by decide)).trans (hw'.rest _))))

theorem packMem_decoded (m : Mem) (p : Addr) {i : Nat} (hi : i < 28) (v : BitVec 32)
    (hv : v.toNat < radix) : decoded (packMem m p i v) p i = v.toNat := by
  have hn : off p (2 * i) ≠ off p (2 * i + 1) := by
    rw [ne_eq, off_eq_iff p (by omega_using [hi]) (by omega_using [hi])]; omega_using []
  simp only [decoded, byteN, packMem, writeW8_apply, hn, ite_false, ite_true,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [radix] at hv
  omega_using [hv]

theorem packMem_outside (m : Mem) (p : Addr) {i : Nat} (hi : i < 28) (v : BitVec 32) :
    Outside p (2 * i) 2 m (packMem m p i v) := by
  intro x hx
  rw [packMem, writeW8_outside _ _ _ (by omega_using [hi]) (by omega_using [hx]),
    writeW8_outside _ _ _ (by omega_using [hi]) (by omega_using [hx])]

theorem packLimb_ok {s : State} {base p : Addr} (hs : Scr s base) (hb : Bounded s.mem base X2)
    {i : Nat} (hi : i < 28) (hp : State.addr (s.gpr .r12) = p)
    (hfit : (s.gpr .r12).toNat + 56 ≤ 2 ^ 32)
    (hw : ∀ j < 2, InRegions s.wr (off p (2 * i + j)) 1) :
    WP isa (.block (packLimb i)) s fun t =>
      decoded t.mem p i = limbs s.mem base X2 i ∧ Outside p (2 * i) 2 s.mem t.mem ∧ Keeps [.r3] s t := by
  refine WP.mono (packStep_ok hs hi hp hfit hw) fun t ⟨tm, tk⟩ => ?_
  refine ⟨?_, ?_, tk⟩
  · rw [tm]; exact packMem_decoded _ _ hi _ (hb i hi)
  · rw [tm]; exact packMem_outside _ _ hi _

end VG.Proof.X448.Arm

end

end


/-!
# X448 on ARMv7: the output buffer

Output stores cover exactly 56 bytes and preserve the disjoint working space.
-/

@[expose] public section

namespace VG.Proof.X448.Arm

open VG VG.Arm VG.Impl.X448.Arm VG.Proof.X448.Radix16

variable {fv : Bool}

/-- Writes to the output preserve a word in the disjoint working space. -/
theorem output_word {m m' : Mem} {base p : Addr} {n d : Nat} (h : Outside p 0 n m m') (hn : n ≤ 56)
    (hd : d + 4 ≤ 8192) (hfar : ∀ j < 8192, 56 ≤ ofs p (off base j)) :
    word m' base d = word m base d := by
  apply Mem.readW_congr
  intro i hi
  rw [Offset.add_add]
  exact h _ (Or.inr (Nat.le_trans (by omega_using [hn] : 0 + n ≤ 56) (hfar _ (by omega_using [hd, hi]))))

theorem output_ok {s : State} {base p : Addr} (hs : Scr s base) (hb : Bounded s.mem base X2)
    (hp : State.addr (s.gpr .r12) = p)
    (hfit : (s.gpr .r12).toNat + 56 ≤ 2 ^ 32) (hw : ∀ j < 56, InRegions s.wr (off p j) 1)
    (hfar : ∀ j < 8192, 56 ≤ ofs p (off base j)) :
    WP isa (.block ((List.range 28).flatMap packLimb)) s fun t =>
      Spec.X448.bytesAt t.mem p 56 = VG.Proof.X25519.leBytes 56 (fe s.mem base X2) ∧
      Outside p 0 56 s.mem t.mem ∧ Keeps [.r3] s t := by
  let inv := fun n (t : State) =>
    (∀ i < n, decoded t.mem p i = limbs s.mem base X2 i) ∧ Outside p 0 (2 * n) s.mem t.mem ∧ Keeps [.r3] s t
  have st : ∀ n t, n < 28 → inv n t → WP isa (.block (packLimb n)) t (inv (n + 1)) := by
    intro n t hn ⟨tf, tm, tk⟩
    have eq : ∀ j < 28, limbs t.mem base X2 j = limbs s.mem base X2 j := by
      intro j hj
      exact congrArg BitVec.toNat (output_word tm (by omega_using [hn]) (by simp only [X2, slot]; omega_using [hj]) hfar)
    have tb : Bounded t.mem base X2 := by intro j hj; rw [eq j hj]; exact hb j hj
    refine WP.mono (packLimb_ok (p := p) (hs.of_keeps tk (by decide)) tb hn (by rw [tk.1 _ (by decide)]; exact hp)
      (by rw [tk.1 _ (by decide)]; exact hfit)
      (by intro j hj; rw [tk.2.2]; exact hw _ (by omega_using [hn, hj]))) fun u ⟨uv, um, uk⟩ => ?_
    refine ⟨?_, (tm.mono (by decide) (by omega_using [])).trans (um.mono (by omega_using []) (by omega_using [])), tk.trans uk⟩
    intro i hi
    by_cases h : i = n
    · subst i; exact uv.trans (eq n hn)
    · have byte : ∀ j < 2, u.mem (off p (2 * i + j)) = t.mem (off p (2 * i + j)) := by
        intro j hj
        exact um _ (Or.inl (by rw [ofs_off' p (by omega_using [hn, hi, hj])]; omega_using [hi, h, hj]))
      simp only [decoded, byteN]
      have b0 := byte 0 (by decide)
      have b1 := byte 1 (by decide)
      simp only [off, Nat.add_zero] at b0 b1
      rw [b0, b1]
      exact tf i (by omega_using [hi, h])
  refine WP.mono (wp_range_flatMap (M := isa) (N := 28) inv st 28 (by decide) s
    ⟨fun _ hi => by omega, Outside.refl _ _ _ _, Keeps.refl _ _⟩) fun t ⟨tf, tm, tk⟩ =>
    ⟨packed_bytes tf, tm, tk⟩

end VG.Proof.X448.Arm

end

end

/-!
# X448 on ARMv7: the result and restored registers

The final multiplication, canonical reduction and encoding produce the affine
coordinate. The eight callee-saved registers are then restored from the
disjoint working space.
-/

@[expose] public section

namespace VG.Proof.X448.Arm

open VG VG.Arm VG.Impl.X448.Arm

variable {fv : Bool}

theorem Outside.frame {base : Addr} {n : Nat} {m m' : Mem} (h : Outside base 0 n m m') :
    Frame [⟨base, n⟩] m m' := fun x hx => h x (Or.inr (by
  have := hx _ (List.mem_singleton_self _)
  simp only [Region.Contains] at this
  change 0 + n ≤ (x - base).toNat
  omega_using [this]))

theorem FieldMem.whole {base : Addr} {o : Nat} {m m' : Mem} (h : FieldMem base o m m')
    (ho : o + 112 ≤ 8192) : Outside base 0 8192 m m' := fun p hp =>
  h p (by omega_using [ho, hp]) (by simp only [ACC]; omega_using [hp])

theorem Outside2.whole {base : Addr} {x nx y ny : Nat} {m m' : Mem}
    (h : Outside2 base x nx y ny m m') (hx : x + nx ≤ 8192) (hy : y + ny ≤ 8192) :
    Outside base 0 8192 m m' := fun p hp => h p (by omega_using [hx, hp]) (by omega_using [hy, hp])

theorem SavedL.field {L : List Reg} {base : Addr} {g : Reg → BitVec 32} {m m' : Mem}
    (h : SavedL L base g m) {o : Nat} (hm : FieldMem base o m m') (ho : 32 ≤ o) : SavedL L base g m' := by
  intro i hi
  exact (hm.word (Or.inl (by omega_using [ho, hi])) (by simp only [ACC]; omega_using [hi])).trans (h i hi)

theorem Saved.field {base : Addr} {g : Reg → BitVec 32} {m m' : Mem} (h : Saved base g m)
    {o : Nat} (hm : FieldMem base o m m') (ho : 32 ≤ o) : Saved base g m' := SavedL.field h hm ho

/-- What the last multiplication and the canonical reduction leave: the
result in slot 1, not yet written. -/
structure FinMid (L : List Reg) (s : State) (base : Addr) (g : Reg → BitVec 32) (v : State) : Prop where
  scr : Scr v base
  bounded : Bounded v.mem base X2
  saved : SavedL L base g v.mem
  keeps : Keeps workRegs s v
  mem : Outside base 0 8192 s.mem v.mem
  result : VG.Proof.X25519.leBytes 56 (fe v.mem base X2) =
    Spec.X448.encodeUCoordinate (E s.mem base 1 * E s.mem base 21)

/-- The last multiplication, then a canonical reduction `red` (inline or a call: what
`freeze_ok` says of it), and what follows. -/
theorem finishWith_ok {L : List Reg} {red : Prog isa} {s : State} {base : Addr}
    (hs : Scr s base) (hb : BoundedEnv s.mem base) {g : Reg → BitVec 32} (sv : SavedL L base g s.mem)
    (hred : ∀ v : State, Scr v base → Bounded v.mem base X2 → WP isa red v fun t =>
      Bounded t.mem base X2 ∧ fe t.mem base X2 = fe v.mem base X2 % Spec.X448.P ∧
      FieldMem base X2 v.mem t.mem ∧ Keeps workRegs v t) :
    WP isa (Op.code fv (.mul X2 X2 T7)) s fun u => WP isa red u (FinMid L s base g) := by
  refine WP.mono (mulCall_ok hs (o := X2) (a := X2) (b := T7) (by decide) (by decide)
    (by decide) (hb 1) (hb 21)) fun u ⟨uk, ub, uv⟩ => ?_
  have us := hs.of_keeps uk.1 (by decide)
  refine WP.mono (hred u us ub) fun v ⟨vb, vv, vm, vk⟩ => ?_
  refine ⟨us.of_keeps vk (by decide), vb, (SavedL.field sv uk.2 (by decide)).field vm (by decide),
    (uk.1.mono ?_).trans vk, (uk.2.whole (by decide)).trans (vm.whole (by decide)), ?_⟩
  · intro r hr; exact List.mem_cons_of_mem _ hr
  · rw [vv, encodeUCoordinate_eq]
    refine congrArg (VG.Proof.X25519.leBytes 56) ?_
    exact congrArg Fin.val uv

/-- The encoding of slot 1 to the output, at `r12`, and the first `n` of the saved registers
restored. -/
theorem finishTail_ok {L W : List Reg} {n : Nat} (hn8 : n ≤ 8)
    (hinj : ∀ i < n, ∀ j < n, L[i]! = L[j]! → i = j) (hmem : ∀ i < n, L[i]! ∈ W) (h0 : .r0 ∉ W)
    {v : State} {base p : Addr} (vs : Scr v base) (vb : Bounded v.mem base X2)
    {g : Reg → BitVec 32} (sv : SavedL L base g v.mem) (hp : State.addr (v.gpr .r12) = p)
    (hfit : (v.gpr .r12).toNat + 56 ≤ 2 ^ 32) (hw : ∀ j < 56, InRegions v.wr (off p j) 1)
    (hfar : ∀ j < 8192, 56 ≤ ofs p (off base j)) :
    WP isa (.block ((List.range 28).flatMap packLimb ++
      (List.range n).map fun i => ld (L[i]!) (4 * i))) v fun t =>
      (∀ i < n, t.gpr (L[i]!) = g (L[i]!)) ∧ Keeps (.r3 :: W) v t ∧
      Spec.X448.bytesAt t.mem p 56 = VG.Proof.X25519.leBytes 56 (fe v.mem base X2) := by
  rw [WP.block_append_iff]
  refine WP.mono (output_ok (p := p) vs vb hp hfit hw hfar) fun w ⟨wv, wm, wk⟩ => ?_
  have svw : SavedL L base g w.mem := fun i hi =>
    (output_word wm (by decide) (by omega_using [hi]) hfar).trans (sv i hi)
  refine WP.mono (restoreL_ok hn8 hinj hmem h0 (vs.of_keeps wk (by decide)) svw)
    fun t ⟨tr, tm, tk⟩ => ⟨tr, (wk.mono ?_).trans (tk.mono ?_), by rw [tm]; exact wv⟩
  · intro r hr; rw [List.mem_singleton.mp hr]; exact List.mem_cons_self
  · intro r hr; exact List.mem_cons_of_mem _ hr

theorem finish_ok {s : State} {base p : Addr} (hs : Scr s base) (hb : BoundedEnv s.mem base)
    (hp : State.addr (s.gpr .r10) = p)
    (hfit : (s.gpr .r10).toNat + 56 ≤ 2 ^ 32) (hw : ∀ j < 56, InRegions s.wr (off p j) 1)
    (hfar : ∀ j < 8192, 56 ≤ ofs p (off base j)) {g : Reg → BitVec 32} (sv : Saved base g s.mem) :
    WP isa (finish fv) s fun t => (∀ i < 8, t.gpr (saved[i]!) = g (saved[i]!)) ∧
      Keeps (.r3 :: .r12 :: saved ++ workRegs) s t ∧
      Spec.X448.bytesAt t.mem p 56 = Spec.X448.encodeUCoordinate (E s.mem base 1 * E s.mem base 21) := by
  unfold finish
  refine WP.seq (WP.mono (finishWith_ok (red := .block freeze) hs hb sv
    fun _ vs vb => freeze_ok vs vb) fun u hu => ?_)
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono hu fun v V => ?_
  refine VG.Proof.X25519.Arm.wp_mov (VG.Proof.X25519.Arm.op2_reg _ _) fun w hw' => ?_
  have e : w.gpr .r12 = s.gpr .r10 := hw'.gpr.trans (V.keeps.1 _ (by decide))
  refine WP.mono (finishTail_ok (by decide) saved_inj saved_mem (by decide)
    (V.scr.of_upd hw' (by decide) (by decide)) (hw'.mem ▸ V.bounded) (hw'.mem ▸ V.saved) (by rw [e]; exact hp)
    (by rw [e]; exact hfit) (by rw [hw'.wr, V.keeps.2.2]; exact hw) hfar) fun t ⟨tr, tk, tb⟩ => ⟨tr,
      (V.keeps.mono (by decide)).trans ((rest_keeps (hw'.rest (by decide))).trans (tk.mono (by decide))), ?_⟩
  rw [tb, hw'.mem]; exact V.result

/-- `x448`'s last multiplication and reduction, and the output's address back in `r12`. -/
theorem finishHead_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BoundedEnv s.mem base)
    {g : Reg → BitVec 32} (sv : SavedL savedL base g s.mem) :
    WP isa (finishHead fv) s fun t => FinMid savedL s base g t ∧ t.gpr .r12 = g .r0 := by
  unfold finishHead
  refine WP.seq (WP.mono (finishWith_ok (red := freezeCall) hs hb sv
    fun _ vs vb => freezeCall_ok vs vb) fun u hu => WP.seq (WP.mono hu fun v V => ?_))
  refine VG.Proof.X25519.Arm.wp_ldr (by decide) (V.scr.ea (by decide)) (V.scr.read (by decide))
    fun w hw' => WP.block_nil ⟨⟨V.scr.of_upd hw' (by decide) (by decide), hw'.mem ▸ V.bounded, hw'.mem ▸ V.saved,
      V.keeps.trans (rest_keeps (hw'.rest (by decide))), hw'.mem ▸ V.mem, hw'.mem ▸ V.result⟩, ?_⟩
  rw [hw'.gpr]
  exact V.saved 7 (by decide)

end VG.Proof.X448.Arm
