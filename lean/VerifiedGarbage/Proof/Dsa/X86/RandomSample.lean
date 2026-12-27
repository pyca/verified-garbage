module

public import VerifiedGarbage.Proof.Dsa.RandomRange
public import VerifiedGarbage.Proof.Dsa.X86.RandomCopy
public import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Dsa.Encoding
import VerifiedGarbage.Proof.Dsa.RandomEncoding
import VerifiedGarbage.Proof.Dsa.X86.RandomPrepare
import VerifiedGarbage.Proof.Dsa.Zero
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Mont.X86.Instr


/-! ### `Dsa.X86.RandomInRange`, which only this module used -/

section

/-!
# Whether a candidate is in range (x86)

`inRange` compares the `width` candidate bytes at the draw's place in the
nonce with q's significant bytes, from their ends: `ebx` is the borrow of
the candidate minus q (`randomBorrow`) and `edi` the OR of the candidate's
bytes. `rangeFinish` leaves `ebx = 1` exactly when the candidate is nonzero
and below q.
-/

@[expose] public section

namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.Random

/-- q's significant bytes. -/
abbrev qSig (s₀ : State) : List Byte := (rQBytes s₀).drop ((rQBytes s₀).length - rWidth s₀)

/-- The comparison after the last `width - k` bytes. -/
structure RangeInv (s₀ t₀ : State) (cs : List Byte) (k : Nat) (t : State) : Prop where
  ready : Ready s₀ t
  mem : t.mem = t₀.mem
  edx : t.gpr .edx = t.gpr .esp + BitVec.ofNat 32 (drawPlace s₀ + k)
  esi : t.gpr .esi = rQ s₀ + BitVec.ofNat 32 ((rQBytes s₀).length - rWidth s₀ + k)
  ecx : t.gpr .ecx = BitVec.ofNat 32 k
  ebx : t.gpr .ebx = BitVec.ofNat 32 (VG.Proof.Dsa.randomBorrow (cs.drop k) ((qSig s₀).drop k))
  edi : (t.gpr .edi).toNat < 256
  ediz : t.gpr .edi = 0 ↔ ∀ b ∈ cs.drop k, b = 0
  keeps : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi, .ebp] t₀ t

/-- The borrow out of `a - (b + c)`, by its sign bit. -/
theorem borrow_bit {a x : Nat} (ha : a < 256) (hx : x ≤ 256) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 x) >>> 31 = BitVec.ofNat 32 (if a < x then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := a) (by omega_arith), Nat.mod_eq_of_lt (a := x) (by omega_arith), Nat.shiftRight_eq_div_pow]
  split <;> rw [BitVec.toNat_ofNat] <;> omega_arith

theorem toNat_setWidth8 (b : Byte) : (b.setWidth 32).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (by decide : 2 ^ 8 ≤ 2 ^ 32))]

theorem ofNat_add_one_sub {x : BitVec 32} {c : Nat} (hc : c + 1 < 2 ^ 32) :
    x + BitVec.ofNat 32 (c + 1) - 1 = x + BitVec.ofNat 32 c := by
  rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, add_ofNat_sub32 _ (by omega_arith) hc]; rfl

/-- One byte, from the end. -/
theorem rangeByte_ok {s₀ t₀ t : State} (A : RandomSignABI s₀) {cs : List Byte} {k : Nat}
    (hcs : cs.length = rWidth s₀) (hk : k < rWidth s₀)
    (hnonce : ∀ i < rWidth s₀, t₀.mem (off (rBase s₀) (drawPlace s₀ + i)) = cs.getD i 0)
    (I : RangeInv s₀ t₀ cs (k + 1) t) :
    WP isa (.block rangeByte) t fun u => RangeInv s₀ t₀ cs k u ∧ u.zf = some (decide (k = 0)) := by
  have hF : Random.frameBytes = 120 := rfl
  obtain hql := rQBytes_le A
  obtain hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  obtain hq := I.ready.q A
  have hqfit := hq.fit
  have hrf := I.ready.rf
  unfold rangeByte borrow
  simp only [List.cons_append, List.nil_append]
  refine wp_subi fun t₁ u₁ _ _ => wp_subi fun t₂ u₂ _ _ => ?_
  obtain e₂ : t₂.gpr .edx = t.gpr .esp + BitVec.ofNat 32 (drawPlace s₀ + k) := by
    rw [u₂.other _ (by decide), u₁.gpr, I.edx, show drawPlace s₀ + (k + 1) = drawPlace s₀ + k + 1 from rfl,
      ofNat_add_one_sub (by unfold drawPlace oNonce; omega_arith)]
  obtain s₂ : t₂.gpr .esi = rQ s₀ + BitVec.ofNat 32 ((rQBytes s₀).length - rWidth s₀ + k) := by
    rw [u₂.gpr, u₁.other _ (by decide), I.esi, show (rQBytes s₀).length - rWidth s₀ + (k + 1) =
      (rQBytes s₀).length - rWidth s₀ + k + 1 from rfl, ofNat_add_one_sub (by omega_arith)]
  obtain esp₂ : t₂.gpr .esp = t.gpr .esp := by rw [u₂.other _ (by decide), u₁.other _ (by decide)]
  obtain hn := hnonce k hk
  rw [← I.mem] at hn
  refine wp_load8 (a := off (rBase s₀) (drawPlace s₀ + k))
    (by rw [ea_at0, e₂]; exact hrf.ptr (by unfold argOff drawPlace oNonce; omega_arith))
    (hrf.read (d := drawPlace s₀ + k) (n := 1) (by unfold drawPlace oNonce; omega_arith) |> fun h => by
      rw [u₂.rd, u₁.rd, u₂.wr, u₁.wr]; exact h) fun t₃ u₃ _ _ => ?_
  rw [u₂.mem, u₁.mem, hn] at u₃
  refine wp_or fun t₄ u₄ => wp_sub fun t₅ u₅ _ => ?_
  obtain hqi : (rQBytes s₀).length - rWidth s₀ + k < (rQBytes s₀).length := by omega_arith
  refine wp_load8 (a := (rQ s₀).setWidth 64 + BitVec.ofNat 64 ((rQBytes s₀).length - rWidth s₀ + k))
    (by rw [ea_at0, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), s₂]
        exact ptr_add (by omega_arith))
    (by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hq.rd _ hqi)
    fun t₆ u₆ _ _ => ?_
  rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, hq.val _ hqi] at u₆
  refine wp_sub fun t₇ u₇ _ => wp_shr (by decide) fun t₈ u₈ _ =>
    wp_mov fun t₉ u₉ => wp_subi fun t₁₀ u₁₀ _ z₁₀ => WP.block_nil ?_
  -- The values.
  obtain hc := VG.Proof.Dsa.randomBorrow_le (cs.drop (k + 1)) ((qSig s₀).drop (k + 1))
  obtain hcs' : k < cs.length := by omega_arith
  obtain hqs' : k < (qSig s₀).length := by simp only [qSig, List.length_drop]; omega_arith
  obtain hqk : (qSig s₀)[k] = (rQBytes s₀)[(rQBytes s₀).length - rWidth s₀ + k] := by
    simp only [qSig, List.getElem_drop]
  obtain hdrop : ∀ (l : List Byte) (h : k < l.length), l.drop k = l[k] :: l.drop (k + 1) := fun l h => by
    rw [List.drop_eq_getElem_cons h]
  obtain hb : VG.Proof.Dsa.randomBorrow (cs.drop k) ((qSig s₀).drop k) =
      if (cs[k]).toNat < ((qSig s₀)[k]).toNat + VG.Proof.Dsa.randomBorrow (cs.drop (k + 1)) ((qSig s₀).drop (k + 1))
      then 1 else 0 := by
    rw [hdrop cs hcs', hdrop (qSig s₀) hqs', VG.Proof.Dsa.randomBorrow]
  obtain hcg : cs.getD k 0 = cs[k] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcs', Option.getD_some]
  obtain eax₇ : t₇.gpr .eax = (cs[k].setWidth 32) - (((qSig s₀)[k]).setWidth 32 +
      BitVec.ofNat 32 (VG.Proof.Dsa.randomBorrow (cs.drop (k + 1)) ((qSig s₀).drop (k + 1)))) := by
    rw [u₇.gpr, u₆.other .eax (by decide), u₆.gpr, u₅.gpr, u₄.other .eax (by decide),
      u₄.other .ebx (by decide), u₃.gpr, u₃.other .ebx (by decide), u₂.other .ebx (by decide),
      u₁.other .ebx (by decide), I.ebx, ← hcg, hqk, BitVec.sub_sub, BitVec.add_comm]
  obtain toOfNat : ∀ b : Byte, b.setWidth 32 = BitVec.ofNat 32 b.toNat := fun b => by
    apply BitVec.eq_of_toNat_eq; rw [toNat_setWidth8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
  have hc' := hc
  rw [toOfNat, toOfNat, BitVec.ofNat_add_ofNat] at eax₇
  obtain kk : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi, .ebp] t t₁₀ :=
    (((((((((u₁.keeps.mono (by decide)).trans (u₂.keeps.mono (by decide))).trans (u₃.keeps.mono (by decide))).trans
      (u₄.keeps.mono (by decide))).trans (u₅.keeps.mono (by decide))).trans (u₆.keeps.mono (by decide))).trans
      (u₇.keeps.mono (by decide))).trans (u₈.keeps.mono (by decide))).trans (u₉.keeps.mono (by decide))).trans
      (u₁₀.keeps.mono (by decide))
  obtain hm : t₁₀.mem = t.mem := by
    rw [u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain edi₁₀ : t₁₀.gpr .edi = t.gpr .edi ||| cs[k].setWidth 32 := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₃.gpr,
      u₂.other _ (by decide), u₁.other _ (by decide), hcg]
  refine ⟨⟨I.ready.congr kk (by rw [hm]; exact Frame.refl _ _), hm.trans I.mem, ?_, ?_, ?_, ?_, ?_, ?_,
    I.keeps.trans kk⟩, ?_⟩
  · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), e₂,
      kk.1 .esp (by decide)]
  · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), s₂]
  · rw [u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), I.ecx, ofNat_pred (Nat.le_add_left 1 k)]; rfl
  · rw [u₁₀.other _ (by decide), u₉.gpr, u₈.gpr, eax₇, borrow_bit (BitVec.isLt _) (by omega_arith), hb]
  · rw [edi₁₀, BitVec.toNat_or]
    exact Nat.or_lt_two_pow (n := 8) I.edi (by rw [toNat_setWidth8]; exact BitVec.isLt _)
  · have key : ∀ x y : BitVec 32, (x ||| y = 0) ↔ (x = 0 ∧ y = 0) := fun x y => BitVec.or_eq_zero_iff
    rw [edi₁₀, key, hdrop cs hcs', I.ediz, List.forall_mem_cons]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, h₁⟩
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h₂
      rw [toNat_setWidth8] at this; exact this
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂, by rw [h₁]; rfl⟩
  · rw [z₁₀, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), I.ecx, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      sub_beq (by omega_arith) (by decide)]
    exact congrArg some (decide_eq_decide.mpr (by omega_arith))

theorem qSig_length {s₀ : State} : (qSig s₀).length = rWidth s₀ := by
  obtain hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  simp only [qSig, List.length_drop]; omega_arith

/-- Whether the candidate `cs` is accepted: nonzero and below q. -/
def accepts (s₀ : State) (cs : List Byte) : Bool :=
  decide (0 < Spec.Dsa.decodeBE cs ∧ Spec.Dsa.decodeBE cs < Spec.Dsa.decodeBE (qSig s₀))

theorem rangeFinish_ok {s₀ t₀ t : State} {cs : List Byte} (hcs : cs.length = rWidth s₀)
    (I : RangeInv s₀ t₀ cs 0 t) :
    WP isa (.block rangeFinish) t fun u => u.gpr .ebx = (if accepts s₀ cs then 1 else 0) ∧
      u.zf = some (!accepts s₀ cs) ∧ u.mem = t₀.mem ∧ Ready s₀ u ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi, .ebp] t₀ u := by
  unfold rangeFinish
  refine wp_movS rfl fun t₁ u₁ _ => wp_subS (src := .reg .edi) rfl fun t₂ u₂ c₂ => ?_
  refine wp_sbb_self c₂ fun t₃ u₃ => wp_and fun t₄ u₄ => wp_test fun t₅ f₅ z₅ => WP.block_nil ?_
  obtain hb := VG.Proof.Dsa.randomBorrow_eq cs (qSig s₀) (by rw [hcs, qSig_length])
  obtain hz : (t.gpr .edi = 0) ↔ Spec.Dsa.decodeBE cs = 0 := by
    rw [VG.Proof.Dsa.decodeBE_eq_zero]; simpa only [List.drop_zero] using I.ediz
  obtain edi : t₁.gpr .edi = t.gpr .edi := u₁.other _ (by decide)
  obtain ebx₄ : t₄.gpr .ebx = (if accepts s₀ cs then 1 else 0) := by
    rw [u₄.gpr, u₃.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), I.ebx,
      u₁.gpr, edi]
    simp only [List.drop_zero, hb]
    unfold accepts
    obtain h0 : (0 < (t.gpr .edi).toNat) ↔ 0 < Spec.Dsa.decodeBE cs := by
      rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ne_eq, ne_eq, ← hz]
      exact not_congr ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
    by_cases hp : 0 < Spec.Dsa.decodeBE cs <;> by_cases hl : Spec.Dsa.decodeBE cs < Spec.Dsa.decodeBE (qSig s₀) <;>
      simp [hp, hl, h0]
  obtain kk : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi, .ebp] t t₅ :=
    ((((u₁.keeps.mono (by decide)).trans (u₂.keeps.mono (by decide))).trans (u₃.keeps.mono (by decide))).trans
      (u₄.keeps.mono (by decide))).trans (f₅.keeps _)
  obtain hm : t₅.mem = t.mem := by rw [f₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨by rw [f₅.gpr]; exact ebx₄, ?_, hm.trans I.mem, I.ready.congr kk (by rw [hm]; exact Frame.refl _ _),
    I.keeps.trans kk⟩
  rw [z₅, ebx₄, BitVec.and_self]
  cases accepts s₀ cs <;> rfl

/-- The comparison's pointers and count. -/
theorem rangeInit_ok {s₀ t : State} (A : RandomSignABI s₀) (h : Ready s₀ t) {cs : List Byte}
    (hq : slot t.mem (rBase s₀) oQ = rQ s₀ + BitVec.ofNat 32 ((rQBytes s₀).length - rWidth s₀))
    (hw : slot t.mem (rBase s₀) oWidth = BitVec.ofNat 32 (rWidth s₀)) (hcs : cs.length = rWidth s₀) :
    WP isa (.block rangeInit) t fun u => RangeInv s₀ t cs (rWidth s₀) u ∧ u.mem = t.mem := by
  obtain hql := rQBytes_le A
  obtain hqn := rQBytes_length A
  obtain hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  unfold rangeInit
  refine wp_movS rfl fun t₁ u₁ _ => wp_addi fun t₂ u₂ => ?_
  obtain h₂ := (h.upd u₁ (by decide)).upd u₂ (by decide)
  refine wp_addS (h₂.argSrc A (j := 6) (by decide)) fun t₃ u₃ _ => ?_
  obtain h₃ := h₂.upd u₃ (by decide)
  refine wp_movS (v := rQ s₀ + BitVec.ofNat 32 ((rQBytes s₀).length - rWidth s₀))
    (by rw [h₃.rf.readSlot (by decide), u₃.mem, u₂.mem, u₁.mem]; exact congrArg some hq) fun t₄ u₄ _ => ?_
  obtain h₄ := h₃.upd u₄ (by decide)
  refine wp_movS (v := BitVec.ofNat 32 (rWidth s₀))
    (by rw [h₄.rf.readSlot (by decide), u₄.mem, u₃.mem, u₂.mem, u₁.mem]; exact congrArg some hw)
    fun t₅ u₅ _ => wp_add fun t₆ u₆ _ => wp_movS rfl fun t₇ u₇ _ => wp_movS rfl fun t₈ u₈ _ =>
      WP.block_nil ?_
  obtain k₈ : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi, .ebp] t t₈ :=
    (((((((u₁.keeps.mono (by decide)).trans (u₂.keeps.mono (by decide))).trans (u₃.keeps.mono (by decide))).trans
      (u₄.keeps.mono (by decide))).trans (u₅.keeps.mono (by decide))).trans (u₆.keeps.mono (by decide))).trans
      (u₇.keeps.mono (by decide))).trans (u₈.keeps.mono (by decide))
  obtain m₈ : t₈.mem = t.mem := by
    rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain hcsd : cs.drop (rWidth s₀) = [] := List.drop_eq_nil_of_le (by omega_arith)
  obtain hqd : (qSig s₀).drop (rWidth s₀) = [] := List.drop_eq_nil_of_le (by rw [qSig_length])
  obtain I₀ : RangeInv s₀ t cs (rWidth s₀) t₈ := by
    refine ⟨h.congr k₈ (by rw [m₈]; exact Frame.refl _ _), m₈, ?_, ?_, ?_, ?_, ?_, ?_, k₈⟩
    · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
        u₄.other _ (by decide), u₃.gpr, u₂.gpr, u₁.gpr, k₈.1 .esp (by decide),
        show X86.arg s₀ 6 = BitVec.ofNat 32 (rQBytes s₀).length by rw [hqn, BitVec.ofNat_toNat, BitVec.setWidth_eq],
        Offset.add_add]
      unfold drawPlace; congr 2; omega_arith
    · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.gpr, u₅.gpr,
        Offset.add_add]
    · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr]
    · rw [u₈.other _ (by decide), u₇.gpr, hcsd, hqd]; rfl
    · rw [u₈.gpr]; decide
    · rw [u₈.gpr, hcsd]; simp
  exact ⟨I₀, m₈⟩

theorem inRange_ok {s₀ t : State} (A : RandomSignABI s₀) (h : Ready s₀ t) {cs : List Byte}
    (hq : slot t.mem (rBase s₀) oQ = rQ s₀ + BitVec.ofNat 32 ((rQBytes s₀).length - rWidth s₀))
    (hw : slot t.mem (rBase s₀) oWidth = BitVec.ofNat 32 (rWidth s₀))
    (hcs : cs.length = rWidth s₀) (hw1 : 1 ≤ rWidth s₀)
    (hnonce : ∀ i < rWidth s₀, t.mem (off (rBase s₀) (drawPlace s₀ + i)) = cs.getD i 0) :
    WP isa inRange t fun u => u.gpr .ebx = (if accepts s₀ cs then 1 else 0) ∧
      u.zf = some (!accepts s₀ cs) ∧ u.mem = t.mem ∧ Ready s₀ u ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi, .ebp] t u := by
  obtain hql := rQBytes_le A
  obtain hqn := rQBytes_length A
  obtain hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  unfold inRange
  refine WP.seq (WP.mono (rangeInit_ok A h hq hw hcs) fun t₈ ⟨I₀, _⟩ => ?_)
  -- The loop.
  refine WP.seq (WP.loop (M := isa) (fun (n : Nat) (u : State) => ∃ k, n = k ∧ 1 ≤ k ∧ k ≤ rWidth s₀ ∧
      RangeInv s₀ t cs k u) (fun n u hu => ?_) (rWidth s₀) t₈ ⟨_, rfl, hw1, Nat.le_refl _, I₀⟩)
  · obtain ⟨k, hn, hk1, hk, J⟩ := hu
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega_arith⟩
    refine WP.mono (rangeByte_ok A hcs (by omega_arith) hnonce J) fun v ⟨J', z⟩ => ?_
    by_cases hj : j = 0
    · left
      subst hj
      exact ⟨by simp only [eval, z, decide_true, Option.map_some, Bool.not_true],
        WP.mono (rangeFinish_ok hcs J') fun u ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
    · right
      exact ⟨by simp only [eval, z, hj, decide_false, Option.map_some, Bool.not_false], j, by omega_arith,
        j, rfl, by omega_arith, by omega_arith, J'⟩

end VG.Proof.Dsa.X86

end

end

/-!
# The copied draw is the specification's candidate (x86)

The bytes `copy` leaves at the draw's place (`copiedList`) decode to the
candidate of FIPS 186-4's rejection sampling, `inRange` accepts exactly the
candidates in `[1, q)`, and the whole `q_len`-byte nonce, with its zero
padding, encodes the candidate.
-/

@[expose] public section

namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.Random

/-- q, as the specification reads it. -/
abbrev rq (s₀ : State) : Nat := Spec.Dsa.decodeBE (rQBytes s₀)

theorem qSig_decode (s₀ : State) : Spec.Dsa.decodeBE (qSig s₀) = rq s₀ :=
  VG.Proof.Dsa.random_significant_drop _

theorem rWidth_eq (s₀ : State) : Spec.Dsa.Random.drawBytes (rq s₀) = rWidth s₀ :=
  VG.Proof.Dsa.random_drawBytes_scan _

/-- The candidate's bytes. -/
def copiedList (bs : List Byte) (mask : BitVec 32) (w : Nat) : List Byte :=
  (List.range w).map (copied bs mask)

theorem copiedList_length (bs : List Byte) (mask : BitVec 32) (w : Nat) : (copiedList bs mask w).length = w := by
  simp [copiedList]

theorem copiedList_getD (bs : List Byte) (mask : BitVec 32) {w i : Nat} (hi : i < w) :
    (copiedList bs mask w).getD i 0 = copied bs mask i := by
  simp [copiedList, List.getD_eq_getElem?_getD, hi]

theorem copiedList_eq {b : Byte} {bs : List Byte} (mask : BitVec 32) :
    copiedList (b :: bs) mask (bs.length + 1) = ((b.setWidth 32 &&& mask).setWidth 8) :: bs := by
  apply List.ext_getElem
  · simp [copiedList]
  · intro i h₁ h₂
    simp only [copiedList, List.getElem_map, List.getElem_range, copied]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_one_ne_zero, ite_false, List.getElem_cons_succ]
      simp only [List.length_cons] at h₂
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < bs.length by omega_using [h₂])]

/-- The leading byte's mask, as `random_candidate_mask` states it. -/
theorem masked_head (s₀ : State) (b : Byte) (hpos : 0 < rWidth s₀) :
    (b.setWidth 32 &&& maskValue (rLead s₀).toNat).setWidth 8 =
      b &&& BitVec.ofNat 8 (2 ^ ((rLead s₀).toNat.log2 + 1) - 1) := by
  obtain hb : 0 < (rLead s₀).toNat := by
    obtain hn := VG.Proof.Dsa.significant_nonzero (rQBytes s₀)
    obtain hz : (rLead s₀).toNat ≠ 0 := by
      intro he
      obtain h0 : rWidth s₀ = 0 := hn.mpr (BitVec.eq_of_toNat_eq he)
      omega_using [hpos, h0]
    omega_using [hz]
  obtain hlog : (rLead s₀).toNat.log2 + 1 ≤ 8 := by
    obtain h := (Nat.log2_lt (by omega_using [hb])).mpr (rLead s₀).isLt
    omega_using [h]
  rw [maskValue_eq _ hb (rLead s₀).isLt, BitVec.setWidth_and, BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_eq, BitVec.setWidth_ofNat_of_le (by decide)]

/-- The copied bytes decode to the candidate. -/
theorem copied_candidate (s₀ : State) {bs : List Byte} (hl : bs.length = rWidth s₀) (hpos : 0 < rWidth s₀) :
    Spec.Dsa.decodeBE (copiedList bs (maskValue (rLead s₀).toNat) (rWidth s₀)) =
      Spec.Dsa.Random.candidate (rq s₀) bs := by
  obtain ⟨b, tl, rfl⟩ : ∃ b tl, bs = b :: tl := by
    cases bs with
    | nil => simp at hl; omega
    | cons b tl => exact ⟨b, tl, rfl⟩
  obtain hw : tl.length + 1 = rWidth s₀ := by simpa using hl
  rw [← hw, copiedList_eq, masked_head s₀ b hpos, VG.Proof.Dsa.random_candidate_mask _ b tl hw]

theorem accepts_candidate (s₀ : State) {bs : List Byte} (hl : bs.length = rWidth s₀) (hpos : 0 < rWidth s₀) :
    accepts s₀ (copiedList bs (maskValue (rLead s₀).toNat) (rWidth s₀)) =
      decide (0 < Spec.Dsa.Random.candidate (rq s₀) bs ∧ Spec.Dsa.Random.candidate (rq s₀) bs < rq s₀) := by
  rw [accepts, copied_candidate s₀ hl hpos, qSig_decode]

theorem decode_padding (bs : List Byte) (n : Nat) :
    Spec.Dsa.decodeBE (List.replicate n 0 ++ bs) = Spec.Dsa.decodeBE bs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, VG.Proof.Dsa.decodeBE_zero_cons]
    exact ih

/-- The whole nonce, its padding and the candidate's bytes, encodes the candidate. -/
theorem nonce_encodes {s₀ : State} (A : RandomSignABI s₀) {m : Mem} {bs : List Byte}
    (hl : bs.length = rWidth s₀) (hpos : 0 < rWidth s₀)
    (hpad : ∀ i < (rQBytes s₀).length - rWidth s₀, m (off (rBase s₀) (oNonce + i)) = 0)
    (hc : ∀ i < rWidth s₀, m (off (rBase s₀) (drawPlace s₀ + i)) = copied bs (maskValue (rLead s₀).toNat) i) :
    Spec.Rsa.bytesAt m (off (rBase s₀) oNonce) (rQBytes s₀).length =
      Spec.Dsa.encodeBE (rQBytes s₀).length (Spec.Dsa.Random.candidate (rq s₀) bs) := by
  have hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  have hql := rQBytes_le A
  let cs := copiedList bs (maskValue (rLead s₀).toNat) (rWidth s₀)
  let pad := (rQBytes s₀).length - rWidth s₀
  let padded := List.replicate pad (0 : Byte) ++ cs
  have hpLen : padded.length = (rQBytes s₀).length := by
    simp only [padded, cs, List.length_append, List.length_replicate, copiedList_length]; omega_using [hfit]
  have hpBytes : Spec.Rsa.bytesAt m (off (rBase s₀) oNonce) (rQBytes s₀).length = padded := by
    apply List.ext_getElem
    · simp only [Spec.Rsa.bytesAt, List.length_map, List.length_range, hpLen]
    · intro i hi hj
      simp only [Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range]
      have he : off (rBase s₀) oNonce + BitVec.ofNat 64 i = off (rBase s₀) (oNonce + i) := by
        simp only [off, BitVec.ofNat_add, BitVec.add_assoc]
      rw [he]
      by_cases hip : i < pad
      · rw [hpad i hip]
        simp only [padded, List.getElem_append_left (as := List.replicate pad (0 : Byte)) (bs := cs)
          (i := i) (by simpa only [List.length_replicate] using hip), List.getElem_replicate]
      · have hk : i - pad < rWidth s₀ := by simp only [hpLen] at hj; omega_using [hpos, hj]
        rw [show oNonce + i = drawPlace s₀ + (i - pad) by unfold drawPlace; omega_using [hip], hc _ hk]
        simp only [padded, List.getElem_append_right (as := List.replicate pad (0 : Byte)) (bs := cs) (i := i)
          (by simpa only [List.length_replicate] using Nat.le_of_not_lt hip), List.length_replicate]
        simp only [cs, copiedList, List.getElem_map, List.getElem_range]
  rw [hpBytes, ← hpLen, ← copied_candidate s₀ hl hpos, ← decode_padding cs pad,
    VG.Proof.Dsa.encodeBE_decodeBE]

end VG.Proof.Dsa.X86

end

/-! ### `Dsa.X86.RandomDraw`, which this module and modules that import it used -/

section

/-!
# One draw (x86)

The sampler's state between draws (`Smp`): what `prepare` stored, the
consumed bytes `used` and the remaining draws, and the nonce's zero
padding. `draw` either finds the tape short, accepts a candidate, or
rejects it and spends a draw of the budget, as FIPS 186-4's sampling does
(`Spec.Dsa.Random.sample`).
-/

@[expose] public section

namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.Random

/-- The sampler's state. -/
structure Smp (s₀ : State) (used draws : Nat) (t : State) : Prop where
  ready : Ready s₀ t
  q : slot t.mem (rBase s₀) oQ = rQ s₀ + BitVec.ofNat 32 ((rQBytes s₀).length - rWidth s₀)
  width : slot t.mem (rBase s₀) oWidth = BitVec.ofNat 32 (rWidth s₀)
  mask : slot t.mem (rBase s₀) oMask = maskValue (rLead s₀).toNat
  usedW : slot t.mem (rBase s₀) oUsed = BitVec.ofNat 32 used
  drawsW : slot t.mem (rBase s₀) oDraws = BitVec.ofNat 32 draws
  pad : ∀ i < (rQBytes s₀).length - rWidth s₀, t.mem (off (rBase s₀) (oNonce + i)) = 0
  usedBound : used ≤ (rInput s₀).rand.length

/-- Where the sampler writes. -/
def sampleRanges : List (Nat × Nat) := [(oUsed, 4), (oDraws, 4), (oStatus, 4), (oNonce, 32)]

theorem slot_outs {B : Addr} {rs : List (Nat × Nat)} {m m' : Mem} (h : Outs B rs m m') {d : Nat}
    (hd : ∀ r ∈ rs, d + 4 ≤ r.1 ∨ r.1 + r.2 ≤ d) (hd' : d + 4 < 2 ^ 64) : slot m' B d = slot m B d :=
  Mem.readW_congr fun i hi => h _ fun r hr => by
    have := hd r hr
    have hi' : i < 4 := hi
    rw [ofs_off B (show d + i < 2 ^ 64 by omega_arith)]; omega_arith

/-- The slots and bytes the sampler changes. -/
abbrev drawRanges (s₀ : State) : List (Nat × Nat) :=
  [(oUsed, 4), (oDraws, 4), (oStatus, 4), (drawPlace s₀, rWidth s₀)]

/-- A memory change apart from the rest of the sampler's state. -/
theorem Smp.of {s₀ t u : State} (A : RandomSignABI s₀) {used draws used' draws' : Nat}
    (S : Smp s₀ used draws t) (hr : Ready s₀ u) (hm : Outs (rBase s₀) (drawRanges s₀) t.mem u.mem)
    (hu : slot u.mem (rBase s₀) oUsed = BitVec.ofNat 32 used')
    (hdw : slot u.mem (rBase s₀) oDraws = BitVec.ofNat 32 draws')
    (hub : used' ≤ (rInput s₀).rand.length) : Smp s₀ used' draws' u := by
  have hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  have hql := rQBytes_le A
  have hd : ∀ d, oDraws + 4 ≤ d → d + 4 ≤ oStatus → slot u.mem (rBase s₀) d = slot t.mem (rBase s₀) d :=
    fun d h₁ h₂ => slot_outs hm (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      unfold oDraws oStatus at *
      rcases hr with rfl | rfl | rfl | rfl
      · right; unfold oUsed; omega_arith
      · right; omega_arith
      · left; omega_arith
      · left; unfold drawPlace oNonce; omega_arith) (by unfold oStatus at h₂; omega_arith)
  refine ⟨hr, (hd _ (by decide) (by decide)).trans S.q, (hd _ (by decide) (by decide)).trans S.width,
    (hd _ (by decide) (by decide)).trans S.mask, hu, hdw, fun i hi => ?_, hub⟩
  rw [hm _ fun r hr => ?_]
  · exact S.pad i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rw [ofs_off0 _ (by unfold oNonce; omega_arith)]
  rcases hr with rfl | rfl | rfl | rfl
  · right; unfold oUsed oNonce; omega_arith
  · right; unfold oDraws oNonce; omega_arith
  · right; unfold oStatus oNonce; omega_arith
  · left; unfold drawPlace; omega_arith

theorem Smp.congr {s₀ t u : State} (A : RandomSignABI s₀) {used draws : Nat} (S : Smp s₀ used draws t)
    (hr : Ready s₀ u) (hm : Outs (rBase s₀) (drawRanges s₀) t.mem u.mem)
    (hu : slot u.mem (rBase s₀) oUsed = slot t.mem (rBase s₀) oUsed)
    (hdw : slot u.mem (rBase s₀) oDraws = slot t.mem (rBase s₀) oDraws) : Smp s₀ used draws u :=
  S.of A hr hm (hu.trans S.usedW) (hdw.trans S.drawsW) S.usedBound

/-- A store to a frame slot. -/
theorem store_outs (B : Addr) (m : Mem) {d : Nat} (v : BitVec 32) {rs : List (Nat × Nat)}
    (hd : (d, 4) ∈ rs) (hb : d + 4 ≤ 2 ^ 64 := by decide) : Outs B rs m (m.writeW (off B d) v) :=
  Outs.of_outside (writeW32_outside m B v hb) hd

/-- Spend a draw of the budget. -/
theorem drawDec_ok {s₀ t : State} (A : RandomSignABI s₀) {used draws : Nat} (S : Smp s₀ used draws t)
    (hd : 1 ≤ draws) (hdb : draws ≤ 128) :
    WP isa (.block [.mov .eax (.mem (sp oDraws)), .alu .sub .eax (.imm 1), .store (sp oDraws) .eax]) t fun u =>
      Keeps [.eax] t u ∧ u.gpr .eax = BitVec.ofNat 32 (draws - 1) ∧
      u.mem = t.mem.writeW (off (rBase s₀) oDraws) (BitVec.ofNat 32 (draws - 1)) ∧ Ready s₀ u ∧
      u.zf = some (decide (draws - 1 = 0)) ∧ Smp s₀ used (draws - 1) u := by
  have h := S.ready
  refine (wp_movS (v := BitVec.ofNat 32 draws) (by rw [h.rf.readSlot (by decide)]; exact congrArg some S.drawsW)
    fun t₁ u₁ _ => wp_subi fun t₂ u₂ _ z₂ => ?_)
  have v₂ : t₂.gpr .eax = BitVec.ofNat 32 (draws - 1) := by
    rw [u₂.gpr, u₁.gpr, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, sub_ofNat hd]
  have f₂ := h.rf.of_keeps ((u₁.keeps.mono (by decide)).trans u₂.keeps)
  refine wp_slot f₂ (by decide) v₂ fun t₃ f₃ m₃ g₃ r₃ w₃ zf₃ _ => WP.block_nil ?_
  have k₃ : Keeps [.eax] t t₃ := ((u₁.keeps.mono (by decide)).trans u₂.keeps).trans ⟨fun r _ => by rw [g₃], r₃, w₃⟩
  have hm₃ : t₃.mem = t.mem.writeW (off (rBase s₀) oDraws) (BitVec.ofNat 32 (draws - 1)) := by
    rw [m₃, u₂.mem, u₁.mem]
  have h₃ : Ready s₀ t₃ := h.congr k₃ (by rw [hm₃]; exact frame_store s₀ _ (by decide) _)
  have z₃ : t₃.zf = some (decide (draws - 1 = 0)) := by
    rw [zf₃, z₂, u₁.gpr, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, sub_beq (by omega_arith) (by decide)]
    exact congrArg some (decide_eq_decide.mpr (by omega_arith))
  have S₃ : Smp s₀ used (draws - 1) t₃ :=
    S.of A h₃ (by rw [hm₃]; exact store_outs _ _ _ (by simp only [drawRanges, List.mem_cons, true_or, or_true]))
      (by rw [hm₃, slot_write_ne _ _ _ (by decide) (by decide) (by decide)]; exact S.usedW)
      (by rw [hm₃, slot_write_self]) S.usedBound
  exact ⟨k₃, by rw [g₃, v₂], hm₃, h₃, z₃, S₃⟩

/-- Accept, or spend a draw. -/
theorem drawFinish_ok {s₀ t : State} (A : RandomSignABI s₀) {used draws : Nat} (S : Smp s₀ used draws t)
    (hd : 1 ≤ draws) (hdb : draws ≤ 128) {acc : Bool} (hz : t.zf = some (!acc)) :
    WP isa drawFinish t fun u => Keeps [.eax] t u ∧ Ready s₀ u ∧
      Outs (rBase s₀) [(oDraws, 4), (oStatus, 4)] t.mem u.mem ∧
      (acc → Smp s₀ used draws u ∧ slot u.mem (rBase s₀) oStatus = 1) ∧
      (acc = false → Smp s₀ used (draws - 1) u ∧
        slot u.mem (rBase s₀) oStatus = (if draws - 1 = 0 then 0 else slot t.mem (rBase s₀) oStatus)) := by
  have hF : Random.frameBytes = 120 := rfl
  have h := S.ready
  unfold drawFinish
  cases acc with
  | true =>
    refine WP.ite true (by simp only [eval, hz, Bool.not_true, Option.map_some, Bool.not_false])
      (fun _ => wp_movS rfl fun t₁ u₁ _ => ?_) (fun e => Bool.noConfusion e)
    refine wp_slot (h.rf.of_keeps u₁.keeps) (by decide) u₁.gpr fun t₂ f₂ m₂ g₂ r₂ w₂ _ _ => WP.block_nil ?_
    have k₂ : Keeps [.eax] t t₂ := u₁.keeps.trans ⟨fun r _ => by rw [g₂], r₂, w₂⟩
    have hm : t₂.mem = t.mem.writeW (off (rBase s₀) oStatus) (1 : BitVec 32) := by rw [m₂, u₁.mem]
    have h₂ : Ready s₀ t₂ := h.congr k₂ (by rw [hm]; exact frame_store s₀ _ (by decide) _)
    refine ⟨k₂, h₂, by rw [hm]; exact store_outs _ _ _ (by decide), fun _ => ⟨S.congr A h₂ ?_ ?_ ?_, ?_⟩,
      fun e => Bool.noConfusion e⟩
    · rw [hm]; exact store_outs _ _ _ (by simp only [drawRanges, List.mem_cons, true_or, or_true])
    · rw [hm, slot_write_ne _ _ _ (by decide) (by decide) (by decide)]
    · rw [hm, slot_write_ne _ _ _ (by decide) (by decide) (by decide)]
    · rw [hm, slot_write_self]
  | false =>
    refine WP.ite false (by simp only [eval, hz, Bool.not_false, Option.map_some, Bool.not_true])
      (fun e => Bool.noConfusion e) (fun _ => ?_)
    refine WP.seq (WP.mono (drawDec_ok A S hd hdb) fun t₃ ⟨k₃, v₃, hm₃, h₃, z₃, S₃⟩ => ?_)
    have f₃ := h₃.rf
    by_cases h0 : draws - 1 = 0
    · refine WP.ite true (by simp only [eval, z₃, h0, decide_true]) (fun _ => ?_) (fun e => Bool.noConfusion e)
      refine wp_slot f₃ (by decide) (by rw [v₃, h0]) fun t₄ f₄ m₄ g₄ r₄ w₄ _ _ => WP.block_nil ?_
      have hm₄ : t₄.mem = t₃.mem.writeW (off (rBase s₀) oStatus) (0 : BitVec 32) := m₄
      have k₄ : Keeps [.eax] t t₄ := k₃.trans ⟨fun r _ => by rw [g₄], r₄, w₄⟩
      have h₄ : Ready s₀ t₄ := h.congr k₄ (by
        rw [hm₄, hm₃]; exact (frame_store s₀ _ (by decide) _).trans (frame_store s₀ _ (by decide) _))
      refine ⟨k₄, h₄, ?_, fun e => Bool.noConfusion e, fun _ => ⟨S₃.congr A h₄ ?_ ?_ ?_, ?_⟩⟩
      · rw [hm₄, hm₃]
        exact (store_outs _ _ _ (by decide)).trans (store_outs _ _ _ (by decide))
      · rw [hm₄]; exact store_outs _ _ _ (by simp only [drawRanges, List.mem_cons, true_or, or_true])
      · rw [hm₄, slot_write_ne _ _ _ (by decide) (by decide) (by decide)]
      · rw [hm₄, slot_write_ne _ _ _ (by decide) (by decide) (by decide)]
      · rw [hm₄, slot_write_self, h0]; rfl
    · refine WP.ite false (by simp only [eval, z₃, h0, decide_false]) (fun e => Bool.noConfusion e)
        (fun _ => WP.block_nil ?_)
      refine ⟨k₃, h₃, by rw [hm₃]; exact store_outs _ _ _ (by decide), fun e => Bool.noConfusion e,
        fun _ => ⟨S₃, ?_⟩⟩
      rw [hm₃, slot_write_ne _ _ _ (by decide) (by decide) (by decide)]
      simp only [h0, ↓reduceIte]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `cmp d, src`, and the borrow. -/
theorem wp_cmpSc {d : Reg} {src : Src} {v : BitVec 32} (h : readSrc s src = some v)
    (k : ∀ t, Fupd s t → t.cf = some (decide ((s.gpr d).toNat < v.toNat)) → WP isa (.block is) t Q) :
    WP isa (.block (.alu .cmp d src :: is)) s Q :=
  cons (s' := arithFlags s (s.gpr d - v) (decide ((s.gpr d).toNat < v.toNat)) (subOverflow (s.gpr d) v (s.gpr d - v)))
    (by simp only [exec, execAlu, h, Option.bind_some])
    (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl)
end

/-- The specification's sampling from `used` on, with `draws` draws. -/
abbrev spl (s₀ : State) (draws used : Nat) : Spec.Dsa.Random.Sample :=
  Spec.Dsa.Random.sample (rq s₀) draws ((rInput s₀).rand.drop used)

/-- A sampling `S` that started at `base` is the one from `used` on. -/
structure SampleRel (s₀ : State) (S : Spec.Dsa.Random.Sample) (base used draws : Nat) : Prop where
  scalarEq : S.scalar = (spl s₀ draws used).scalar
  usedEq : base + S.used = used + (spl s₀ draws used).used
  statusEq : VG.Proof.Dsa.Random.sampleStatus S = VG.Proof.Dsa.Random.sampleStatus (spl s₀ draws used)

/-- What a sampling `S` that started at `base` leaves. -/
structure SampleOut (s₀ : State) (base : Nat) (S : Spec.Dsa.Random.Sample) (u : State) : Prop where
  smp : ∃ d, Smp s₀ (base + S.used) d u
  status : slot u.mem (rBase s₀) oStatus = BitVec.ofNat 32 (VG.Proof.Dsa.Random.sampleStatus S)
  nonce : ∀ k, S.scalar = some k → Spec.Rsa.bytesAt u.mem (off (rBase s₀) oNonce) (rQBytes s₀).length =
    Spec.Dsa.encodeBE (rQBytes s₀).length k

theorem sampleStatus_le (S : Spec.Dsa.Random.Sample) : VG.Proof.Dsa.Random.sampleStatus S ≤ 2 := by
  unfold VG.Proof.Dsa.Random.sampleStatus; split
  · decide
  · split <;> decide

abbrev sampleRegs : List Reg := [.eax, .ebx, .ecx, .edx, .esi, .edi, .ebp]

/-- The tape's remaining bytes against the width. -/
theorem drawHead_ok {s₀ t : State} (A : RandomSignABI s₀) {used draws : Nat} (S : Smp s₀ used draws t) :
    WP isa (.block [.mov .eax (.mem (arg aRandLen)), .alu .sub .eax (.mem (sp oUsed)),
      .alu .cmp .eax (.mem (sp oWidth))]) t fun u => Smp s₀ used draws u ∧ u.mem = t.mem ∧
      Keeps sampleRegs t u ∧ u.cf = some (decide ((rInput s₀).rand.length - used < rWidth s₀)) := by
  have h := S.ready
  have hub := S.usedBound
  have hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  have hql := rQBytes_le A
  have hrl : (rInput s₀).rand.length = (X86.arg s₀ 10).toNat := by simp only [rInput, rBytes_length]
  refine wp_movS (h.argSrc A (j := 10) (by decide)) fun t₁ u₁ _ => ?_
  have h₁ := h.upd u₁ (by decide)
  refine wp_subS (v := BitVec.ofNat 32 used)
    (by rw [h₁.rf.readSlot (by decide), u₁.mem]; exact congrArg some S.usedW) fun t₂ u₂ _ => ?_
  have h₂ := h₁.upd u₂ (by decide)
  refine wp_cmpSc (v := BitVec.ofNat 32 (rWidth s₀))
    (by rw [h₂.rf.readSlot (by decide), u₂.mem, u₁.mem]; exact congrArg some S.width) fun t₃ f₃ c₃ => WP.block_nil ?_
  have h₃ := h₂.fupd f₃
  have k₃ : Keeps sampleRegs t t₃ := ((u₁.keeps.mono (by decide)).trans (u₂.keeps.mono (by decide))).trans (f₃.keeps _)
  have m₃ : t₃.mem = t.mem := by rw [f₃.mem, u₂.mem, u₁.mem]
  have e10 : X86.arg s₀ 10 = BitVec.ofNat 32 (rInput s₀).rand.length := by
    rw [hrl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [u₂.gpr, u₁.gpr, e10, sub_ofNat hub, toNat_ofNat_lt (by have := (X86.arg s₀ 10).isLt; omega_arith),
    toNat_ofNat_lt (by omega_arith)] at c₃
  exact ⟨S.congr A h₃ (by rw [m₃]; exact Outs.refl _ _ _) (by rw [m₃]) (by rw [m₃]), m₃, k₃, c₃⟩

/-- Consume a complete draw. -/
theorem drawUsed_ok {s₀ t : State} (A : RandomSignABI s₀) {used draws : Nat} (S : Smp s₀ used draws t)
    (hfull : used + rWidth s₀ ≤ (rInput s₀).rand.length) :
    WP isa (.block [.mov .eax (.mem (sp oUsed)), .alu .add .eax (.mem (sp oWidth)), .store (sp oUsed) .eax]) t
      fun u => Smp s₀ (used + rWidth s₀) draws u ∧
        u.mem = t.mem.writeW (off (rBase s₀) oUsed) (BitVec.ofNat 32 (used + rWidth s₀)) ∧
        Keeps sampleRegs t u := by
  have h₄ := S.ready
  refine wp_movS (v := BitVec.ofNat 32 used)
    (by rw [h₄.rf.readSlot (by decide)]; exact congrArg some S.usedW) fun t₅ u₅ _ => ?_
  have h₅ := h₄.upd u₅ (by decide)
  refine wp_addS (v := BitVec.ofNat 32 (rWidth s₀))
    (by rw [h₅.rf.readSlot (by decide), u₅.mem]; exact congrArg some S.width) fun t₆ u₆ _ => ?_
  have h₆ := h₅.upd u₆ (by decide)
  refine wp_slot h₆.rf (by decide) (v := BitVec.ofNat 32 (used + rWidth s₀))
    (by rw [u₆.gpr, u₅.gpr, BitVec.ofNat_add]) fun t₇ f₇ m₇ g₇ r₇ w₇ _ _ => WP.block_nil ?_
  have hm₇ : t₇.mem = t.mem.writeW (off (rBase s₀) oUsed) (BitVec.ofNat 32 (used + rWidth s₀)) := by
    rw [m₇, u₆.mem, u₅.mem]
  have k₇ : Keeps sampleRegs t t₇ :=
    ((u₅.keeps.mono (by decide)).trans (u₆.keeps.mono (by decide))).trans ⟨fun r _ => by rw [g₇], r₇, w₇⟩
  have h₇ : Ready s₀ t₇ := h₄.congr k₇ (by rw [hm₇]; exact frame_store s₀ _ (by decide) _)
  have o₇ : Outs (rBase s₀) [(oUsed, 4)] t.mem t₇.mem := by rw [hm₇]; exact store_outs _ _ _ (by decide)
  exact ⟨S.of A h₇ (o₇.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [drawRanges])
    (by rw [hm₇, slot_write_self]) (by rw [hm₇, slot_write_ne _ _ _ (by decide) (by decide) (by decide)]; exact S.drawsW)
    hfull, hm₇, k₇⟩

/-- The copy, apart from the rest of the sampler's state. -/
theorem drawCopy_ok {s₀ t : State} (A : RandomSignABI s₀) {used draws : Nat} (S : Smp s₀ used draws t)
    (hfull : used + rWidth s₀ ≤ (rInput s₀).rand.length) (hw1 : 1 ≤ rWidth s₀) :
    WP isa copy t fun u => Smp s₀ used draws u ∧
      (∀ i < rWidth s₀, u.mem (off (rBase s₀) (drawPlace s₀ + i)) =
        copied (drawBytes s₀ used) (maskValue (rLead s₀).toNat) i) ∧
      Outside (rBase s₀) (drawPlace s₀) (rWidth s₀) t.mem u.mem ∧
      Keeps [.eax, .ecx, .edx, .esi] t u := by
  have hql := rQBytes_le A
  have hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  refine WP.mono (copy_ok A S.ready S.usedW S.width S.mask hfull hw1) fun t₄ ⟨h₄, hc₄, ho₄, k₄⟩ => ?_
  have o₄ : Outs (rBase s₀) (drawRanges s₀) t.mem t₄.mem :=
    Outs.of_outside ho₄ (by simp only [drawRanges, List.mem_cons, true_or, or_true])
  have sl₄ : ∀ d, d + 4 ≤ oNonce → slot t₄.mem (rBase s₀) d = slot t.mem (rBase s₀) d := fun d hd' =>
    slot_outs (Outs.of_outside ho₄ (List.mem_singleton_self _)) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; left; unfold drawPlace; omega_arith) (by unfold oNonce at hd'; omega_arith)
  exact ⟨S.congr A h₄ o₄ (sl₄ _ (by decide)) (sl₄ _ (by decide)), hc₄, ho₄, k₄⟩

/-- The nonce's bytes survive the store of `used`. -/
theorem drawUsed_bytes {s₀ : State} (A : RandomSignABI s₀) {t u : State} {used v : Nat}
    (hm : u.mem = t.mem.writeW (off (rBase s₀) oUsed) (BitVec.ofNat 32 v))
    (hc : ∀ i < rWidth s₀, t.mem (off (rBase s₀) (drawPlace s₀ + i)) =
      copied (drawBytes s₀ used) (maskValue (rLead s₀).toNat) i) :
    ∀ i < rWidth s₀, u.mem (off (rBase s₀) (drawPlace s₀ + i)) =
      copied (drawBytes s₀ used) (maskValue (rLead s₀).toNat) i := fun i hi => by
  have hql := rQBytes_le A
  have hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  have o₇ : Outs (rBase s₀) [(oUsed, 4)] t.mem u.mem := by rw [hm]; exact store_outs _ _ _ (by decide)
  rw [o₇ _ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [ofs_off0 _ (by unfold drawPlace oNonce; omega_arith)]; right; unfold drawPlace oNonce oUsed; omega_arith]
  exact hc i hi

theorem draw_ok {s₀ t : State} (A : RandomSignABI s₀) {used draws : Nat} (S : Smp s₀ used draws t)
    (hd : 1 ≤ draws) (hdb : draws ≤ 128) (hq : 1 < rq s₀)
    (hst : slot t.mem (rBase s₀) oStatus = 4) :
    WP isa draw t fun u => Ready s₀ u ∧ Outs (rBase s₀) sampleRanges t.mem u.mem ∧ Keeps sampleRegs t u ∧
      ((slot u.mem (rBase s₀) oStatus = 4 ∧ 2 ≤ draws ∧ Smp s₀ (used + rWidth s₀) (draws - 1) u ∧
          (∀ S' base, SampleRel s₀ S' base used draws → SampleRel s₀ S' base (used + rWidth s₀) (draws - 1)) ∧
          (spl s₀ draws used).trace = 0 :: (spl s₀ (draws - 1) (used + rWidth s₀)).trace) ∨
        (slot u.mem (rBase s₀) oStatus ≠ 4 ∧
          (∀ S' base, SampleRel s₀ S' base used draws → SampleOut s₀ base S' u) ∧
          ((spl s₀ draws used).trace.head? ≠ some 0 ∨ draws = 1))) := by
  have hF : Random.frameBytes = 120 := rfl
  have hql := rQBytes_le A
  have hfit : rWidth s₀ ≤ (rQBytes s₀).length := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  have hw1 : 1 ≤ rWidth s₀ := by
    exact Nat.pos_of_ne_zero ((VG.Proof.Dsa.random_valid_scan (rQBytes s₀)).mp hq).1
  have h := S.ready
  have hrl : (rInput s₀).rand.length = (X86.arg s₀ 10).toNat := by simp only [rInput, rBytes_length]
  have hub := S.usedBound
  obtain ⟨d', rfl⟩ : ∃ d', draws = d' + 1 := ⟨draws - 1, by omega_arith⟩
  have hdw : Spec.Dsa.Random.drawBytes (rq s₀) = rWidth s₀ := rWidth_eq s₀
  have hrlen : ((rInput s₀).rand.drop used).length = (rInput s₀).rand.length - used := List.length_drop
  unfold draw
  refine WP.seq (WP.mono (drawHead_ok A S) fun t₃ ⟨S₃, m₃, k₃, c₃⟩ => ?_)
  have h₃ := S₃.ready
  by_cases hshort : (rInput s₀).rand.length - used < rWidth s₀
  · -- The tape is short.
    refine WP.ite true (by simp only [eval, c₃, hshort, decide_true]) (fun _ => ?_) (fun e => Bool.noConfusion e)
    refine wp_movS rfl fun t₄ u₄ _ => wp_slot (h₃.rf.of_keeps u₄.keeps) (by decide) u₄.gpr
      fun t₅ f₅ m₅ g₅ r₅ w₅ _ _ => WP.block_nil ?_
    have k₅ : Keeps sampleRegs t t₅ := (k₃.trans (u₄.keeps.mono (by decide))).trans ⟨fun r _ => by rw [g₅], r₅, w₅⟩
    have hm₅ : t₅.mem = t.mem.writeW (off (rBase s₀) oStatus) (2 : BitVec 32) := by rw [m₅, u₄.mem, m₃]
    have h₅ : Ready s₀ t₅ := h.congr k₅ (by rw [hm₅]; exact frame_store s₀ _ (by decide) _)
    have S₅ : Smp s₀ used (d' + 1) t₅ := S.congr A h₅
      (by rw [hm₅]; exact store_outs _ _ _ (by simp only [drawRanges, List.mem_cons, true_or, or_true]))
      (by rw [hm₅, slot_write_ne _ _ _ (by decide) (by decide) (by decide)])
      (by rw [hm₅, slot_write_ne _ _ _ (by decide) (by decide) (by decide)])
    have hspl : spl s₀ (d' + 1) used = ⟨none, 0, [2]⟩ :=
      VG.Proof.Dsa.Random.sample_short _ _ _ hq (by rw [hdw, hrlen]; exact hshort)
    refine ⟨h₅, by rw [hm₅]; exact store_outs _ _ _ (by decide), k₅, .inr ⟨?_, fun S' base R => ⟨?_, ?_, ?_⟩,
      .inl (by rw [hspl]; simp)⟩⟩
    · rw [hm₅, slot_write_self]; decide
    · exact ⟨d' + 1, by rw [R.usedEq, hspl]; exact S₅⟩
    · rw [hm₅, slot_write_self, R.statusEq, hspl]; rfl
    · intro k hk; rw [R.scalarEq, hspl] at hk; simp at hk
  · -- A complete draw.
    refine WP.ite false (by simp only [eval, c₃, hshort, decide_false]) (fun e => Bool.noConfusion e) (fun _ => ?_)
    have hfull : used + rWidth s₀ ≤ (rInput s₀).rand.length := by omega_arith
    have hdl : (drawBytes s₀ used).length = rWidth s₀ := by
      simp only [drawBytes, List.length_take, List.length_drop]; omega_arith
    have hnp : ∀ i, i < rWidth s₀ → oNonce ≤ drawPlace s₀ + i ∧ drawPlace s₀ + i < oNonce + 32 := by
      intro i hi; unfold drawPlace; omega_arith
    -- The copy.
    refine WP.seq (WP.mono (drawCopy_ok A S₃ hfull hw1) fun t₄ ⟨S₄, hc₄, ho₄, k₄⟩ => ?_)
    -- The consumption.
    refine WP.seq (WP.mono (drawUsed_ok A S₄ hfull) fun t₇ ⟨S₇, hm₇, k₇⟩ => ?_)
    have h₇ := S₇.ready
    have o₇ : Outs (rBase s₀) [(oUsed, 4)] t₄.mem t₇.mem := by rw [hm₇]; exact store_outs _ _ _ (by decide)
    have hc₇ := drawUsed_bytes A hm₇ hc₄
    -- The comparison.
    let cs := copiedList (drawBytes s₀ used) (maskValue (rLead s₀).toNat) (rWidth s₀)
    refine WP.seq (WP.mono (inRange_ok A h₇ (cs := cs) S₇.q S₇.width (copiedList_length _ _ _) hw1
      fun i hi => by rw [copiedList_getD _ _ hi]; exact hc₇ i hi) fun t₈ ⟨_, z₈, m₈, h₈, k₈⟩ => ?_)
    have S₈ : Smp s₀ (used + rWidth s₀) (d' + 1) t₈ :=
      S₇.congr A h₈ (by rw [m₈]; exact Outs.refl _ _ _) (by rw [m₈]) (by rw [m₈])
    have hacc : accepts s₀ cs = decide (0 < Spec.Dsa.Random.candidate (rq s₀) (drawBytes s₀ used) ∧
        Spec.Dsa.Random.candidate (rq s₀) (drawBytes s₀ used) < rq s₀) := accepts_candidate s₀ hdl hw1
    have htake : ((rInput s₀).rand.drop used).take (Spec.Dsa.Random.drawBytes (rq s₀)) = drawBytes s₀ used := by
      rw [hdw]
    refine WP.mono (drawFinish_ok A S₈ (by omega_arith) hdb z₈) fun u ⟨k₉, h₉, o₉, hT, hF'⟩ => ?_
    have outs : Outs (rBase s₀) sampleRanges t.mem u.mem := by
      have e₁ : Outs (rBase s₀) sampleRanges t.mem t₃.mem := by rw [m₃]; exact Outs.refl _ _ _
      have e₂ : Outs (rBase s₀) sampleRanges t₃.mem t₄.mem := fun x hx => ho₄ x (by
        have := hx (oNonce, 32) (by decide)
        rw [Nat.lt_iff_add_one_le] at this ⊢
        unfold drawPlace oNonce at *; omega_arith)
      have e₃ : Outs (rBase s₀) sampleRanges t₄.mem t₇.mem := o₇.mono (by decide)
      have e₄ : Outs (rBase s₀) sampleRanges t₇.mem t₈.mem := by rw [m₈]; exact Outs.refl _ _ _
      exact (((e₁.trans e₂).trans e₃).trans e₄).trans (o₉.mono (by decide))
    have keeps : Keeps sampleRegs t u :=
      (((k₃.trans (k₄.mono (by decide))).trans k₇).trans k₈).trans (k₉.mono (by decide))
    -- The nonce's bytes survive the stores of the slots.
    have hc₉ : ∀ i < rWidth s₀, u.mem (off (rBase s₀) (drawPlace s₀ + i)) =
        copied (drawBytes s₀ used) (maskValue (rLead s₀).toNat) i := fun i hi => by
      have hle : ∀ r ∈ ([(oDraws, 4), (oStatus, 4)] : List (Nat × Nat)), r.1 + r.2 ≤ oNonce := by decide
      rw [o₉ _ fun r hr => by
        have := hle r hr
        rw [ofs_off0 _ (by unfold drawPlace oNonce; omega_arith)]
        right; unfold drawPlace oNonce at *; omega_arith, m₈]
      exact hc₇ i hi
    have st₈ : slot t₈.mem (rBase s₀) oStatus = 4 := by
      rw [m₈, hm₇, slot_write_ne _ _ _ (by decide) (by decide) (by decide),
        slot_outs (Outs.of_outside ho₄ (List.mem_singleton_self _)) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; left; unfold drawPlace oNonce oStatus; omega_arith) (by decide),
        m₃, hst]
    cases ha : accepts s₀ cs with
    | true =>
      obtain ⟨S₉, st₉⟩ := hT ha
      have hk : 0 < Spec.Dsa.Random.candidate (rq s₀) (drawBytes s₀ used) ∧
          Spec.Dsa.Random.candidate (rq s₀) (drawBytes s₀ used) < rq s₀ := by
        rw [hacc] at ha; exact of_decide_eq_true ha
      have hspl : spl s₀ (d' + 1) used =
          ⟨some (Spec.Dsa.Random.candidate (rq s₀) (drawBytes s₀ used)), rWidth s₀, [1]⟩ := by
        rw [spl, VG.Proof.Dsa.Random.sample_accept _ _ _ hq (by rw [hdw, hrlen]; omega_arith) (by rw [htake]; exact hk),
          htake, hdw]
      refine ⟨h₉, outs, keeps, .inr ⟨by rw [st₉]; decide, fun S' base R => ⟨?_, ?_, ?_⟩,
        .inl (by rw [hspl]; simp)⟩⟩
      · exact ⟨d' + 1, by rw [R.usedEq, hspl]; exact S₉⟩
      · rw [st₉, R.statusEq, hspl]; rfl
      · intro k hk'
        rw [R.scalarEq, hspl] at hk'
        cases hk'
        exact nonce_encodes A hdl hw1 S₉.pad hc₉
    | false =>
      obtain ⟨S₉, st₉⟩ := hF' ha
      have hk : ¬ (0 < Spec.Dsa.Random.candidate (rq s₀) (drawBytes s₀ used) ∧
          Spec.Dsa.Random.candidate (rq s₀) (drawBytes s₀ used) < rq s₀) := by
        rw [hacc] at ha; exact of_decide_eq_false ha
      have hnext : ((rInput s₀).rand.drop used).drop (Spec.Dsa.Random.drawBytes (rq s₀)) =
          (rInput s₀).rand.drop (used + rWidth s₀) := by
        rw [List.drop_drop, hdw]
      have hspl : spl s₀ (d' + 1) used =
          { spl s₀ d' (used + rWidth s₀) with
            used := rWidth s₀ + (spl s₀ d' (used + rWidth s₀)).used,
            trace := 0 :: (spl s₀ d' (used + rWidth s₀)).trace } := by
        rw [spl, VG.Proof.Dsa.Random.sample_reject _ _ _ hq (by rw [hdw, hrlen]; omega_arith) (by rw [htake]; exact hk),
          hnext, hdw]
      have hstatus : VG.Proof.Dsa.Random.sampleStatus (spl s₀ (d' + 1) used) =
          VG.Proof.Dsa.Random.sampleStatus (spl s₀ d' (used + rWidth s₀)) := by
        rw [hspl]; exact VG.Proof.Dsa.Random.sampleStatus_reject _ _ _ _
      have rel : ∀ S' base, SampleRel s₀ S' base used (d' + 1) → SampleRel s₀ S' base (used + rWidth s₀) d' :=
        fun S' base R => ⟨by rw [R.scalarEq, hspl], by rw [R.usedEq, hspl]; dsimp only; omega_arith,
          R.statusEq.trans hstatus⟩
      by_cases h0 : d' = 0
      · subst h0
        refine ⟨h₉, outs, keeps, .inr ⟨by rw [st₉]; simp only [Nat.add_sub_cancel, ↓reduceIte]; decide,
          fun S' base R => ?_, .inr rfl⟩⟩
        have R' := rel S' base R
        have h0s : spl s₀ 0 (used + rWidth s₀) = ⟨none, 0, [3]⟩ := rfl
        refine ⟨⟨0, by rw [R'.usedEq, h0s]; exact S₉⟩, ?_, ?_⟩
        · rw [st₉, R'.statusEq, h0s]; simp only [Nat.add_sub_cancel, ↓reduceIte]; rfl
        · intro k hk'; rw [R'.scalarEq, h0s] at hk'; simp at hk'
      · refine ⟨h₉, outs, keeps, .inl ⟨?_, by omega_arith, by simpa using S₉, fun S' base R => by simpa using rel S' base R,
          by rw [hspl, Nat.add_sub_cancel]⟩⟩
        rw [st₉]; simp only [Nat.add_sub_cancel, h0, ↓reduceIte]; exact st₈

end VG.Proof.Dsa.X86

end

end

/-!
# Sampling a nonce (x86)

`sample` draws until a candidate is accepted, the tape is short, or the
budget of 128 draws is spent, as `Spec.Dsa.Random.sample (rq s₀) 128`
does from the tape's byte `used` on (`SampleOut`).
-/

@[expose] public section

namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.Random

theorem Smp.mem {s₀ t u : State} (A : RandomSignABI s₀) {used draws : Nat} (S : Smp s₀ used draws t)
    (hr : Ready s₀ u) (hm : u.mem = t.mem) : Smp s₀ used draws u :=
  S.congr A hr (by rw [hm]; exact Outs.refl _ _ _) (by rw [hm]) (by rw [hm])

theorem SampleOut.mem {s₀ v u : State} (A : RandomSignABI s₀) {base : Nat} {S : Spec.Dsa.Random.Sample}
    (O : SampleOut s₀ base S v) (hr : Ready s₀ u) (hm : u.mem = v.mem) : SampleOut s₀ base S u :=
  ⟨let ⟨d, Sd⟩ := O.smp; ⟨d, Sd.mem A hr hm⟩, by rw [hm]; exact O.status, by rw [hm]; exact O.nonce⟩

/-- A new budget of 128 draws. -/
theorem sampleInit_ok {s₀ t : State} (A : RandomSignABI s₀) {used d₀ : Nat} (S : Smp s₀ used d₀ t) :
    WP isa (.block [.mov .eax (.imm 128), .store (sp oDraws) .eax, .mov .eax (.imm 4), .store (sp oStatus) .eax]) t
      fun u => Smp s₀ used 128 u ∧ slot u.mem (rBase s₀) oStatus = 4 ∧
        Outs (rBase s₀) [(oDraws, 4), (oStatus, 4)] t.mem u.mem ∧ Keeps sampleRegs t u := by
  have h := S.ready
  refine (wp_movS rfl fun t₁ u₁ _ => wp_slot (h.rf.of_keeps u₁.keeps) (by decide) u₁.gpr
    fun t₂ f₂ m₂ g₂ r₂ w₂ _ _ => wp_movS rfl fun t₃ u₃ _ => wp_slot (f₂.of_keeps u₃.keeps) (by decide) u₃.gpr
    fun t₄ f₄ m₄ g₄ r₄ w₄ _ _ => WP.block_nil ?_)
  have hm₄ : t₄.mem = (t.mem.writeW (off (rBase s₀) oDraws) (128 : BitVec 32)).writeW
      (off (rBase s₀) oStatus) (4 : BitVec 32) := by rw [m₄, u₃.mem, m₂, u₁.mem]
  have k₄ : Keeps sampleRegs t t₄ := (((u₁.keeps.mono (by decide)).trans ⟨fun r _ => by rw [g₂], r₂, w₂⟩).trans
    (u₃.keeps.mono (by decide))).trans ⟨fun r _ => by rw [g₄], r₄, w₄⟩
  have h₄ : Ready s₀ t₄ := h.congr k₄ (by
    rw [hm₄]; exact (frame_store s₀ _ (by decide) _).trans (frame_store s₀ _ (by decide) _))
  have o₄ : Outs (rBase s₀) [(oDraws, 4), (oStatus, 4)] t.mem t₄.mem := by
    rw [hm₄]; exact (store_outs _ _ _ (by decide)).trans (store_outs _ _ _ (by decide))
  have S₄ : Smp s₀ used 128 t₄ := S.of A h₄ (o₄.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [drawRanges])
    (by rw [hm₄, slot_write_ne _ _ _ (by decide) (by decide) (by decide),
      slot_write_ne _ _ _ (by decide) (by decide) (by decide)]; exact S.usedW)
    (by rw [hm₄, slot_write_ne _ _ _ (by decide) (by decide) (by decide), slot_write_self]; rfl) S.usedBound
  have st₄ : slot t₄.mem (rBase s₀) oStatus = 4 := by rw [hm₄, slot_write_self]
  exact ⟨S₄, st₄, o₄, k₄⟩

theorem sample_ok {s₀ t : State} (A : RandomSignABI s₀) {used d₀ : Nat} (S : Smp s₀ used d₀ t)
    (hq : 1 < rq s₀) :
    WP isa sample t fun u => SampleOut s₀ used (spl s₀ 128 used) u ∧
      u.gpr .eax = BitVec.ofNat 32 (VG.Proof.Dsa.Random.sampleStatus (spl s₀ 128 used)) ∧
      Ready s₀ u ∧ Outs (rBase s₀) sampleRanges t.mem u.mem ∧ Keeps sampleRegs t u := by
  unfold sample
  refine WP.seq (WP.mono (sampleInit_ok A S) fun t₄ ⟨S₄, st₄, o₄, k₄⟩ => ?_)
  let S₀ := spl s₀ 128 used
  refine WP.seq (WP.loop (M := isa) (fun (n : Nat) (u : State) => ∃ used', 1 ≤ n ∧ n ≤ 128 ∧
      Smp s₀ used' n u ∧ slot u.mem (rBase s₀) oStatus = 4 ∧ SampleRel s₀ S₀ used used' n ∧
      Outs (rBase s₀) sampleRanges t.mem u.mem ∧ Keeps sampleRegs t u) (fun n u hu => ?_) 128 t₄
    ⟨used, by decide, by decide, S₄, st₄, ⟨rfl, rfl, rfl⟩, o₄.mono (by decide), k₄⟩)
  obtain ⟨used', hn1, hn, Sm, st, R, ou, ku⟩ := hu
  refine WP.seq (WP.mono (draw_ok A Sm hn1 hn hq st) fun v ⟨hv, ov, kv, hcase⟩ => ?_)
  refine wp_movS (v := slot v.mem (rBase s₀) oStatus) (hv.rf.readSlot (by decide)) fun v₁ uv₁ _ =>
    wp_cmpi fun v₂ fv₂ _ zv₂ => WP.block_nil ?_
  have hv₂ : Ready s₀ v₂ := (hv.upd uv₁ (by decide)).fupd fv₂
  have mv₂ : v₂.mem = v.mem := by rw [fv₂.mem, uv₁.mem]
  have kv₂ : Keeps sampleRegs t v₂ := ((ku.trans kv).trans (uv₁.keeps.mono (by decide))).trans (fv₂.keeps _)
  have ov₂ : Outs (rBase s₀) sampleRanges t.mem v₂.mem := by rw [mv₂]; exact ou.trans ov
  rcases hcase with ⟨stv, h2, Sv, rel, _⟩ | ⟨stv, out, _⟩
  · right
    refine ⟨by simp only [eval, zv₂, uv₁.gpr, stv]; rfl, n - 1, by omega_using [hn1], used' + rWidth s₀, by omega_using [h2], by omega_using [hn],
      Sv.mem A hv₂ mv₂, by rw [mv₂]; exact stv, rel S₀ used R, ov₂, kv₂⟩
  · have O := out S₀ used R
    have hz : (slot v.mem (rBase s₀) oStatus - 4 == 0) = false := by
      rw [O.status, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
        sub_beq (by have := sampleStatus_le S₀; omega_using [this]) (by decide)]
      have := sampleStatus_le S₀
      simp only [decide_eq_false_iff_not]; omega_using [this]
    left
    refine ⟨by simp only [eval, zv₂, uv₁.gpr, hz], ?_⟩
    refine wp_movS (v := slot v₂.mem (rBase s₀) oStatus) (hv₂.rf.readSlot (by decide)) fun u uu _ =>
      WP.block_nil ?_
    have hu : Ready s₀ u := hv₂.upd uu (by decide)
    have mu : u.mem = v.mem := by rw [uu.mem, mv₂]
    refine ⟨O.mem A hu mu, by rw [uu.gpr, mv₂, O.status], hu, by rw [uu.mem]; exact ov₂,
      kv₂.trans (uu.keeps.mono (by decide))⟩

end VG.Proof.Dsa.X86
