module

-- separate module: the digits' straight-line code and its values, a stage of `xmssTree`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86.XmssTBase
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.XmssTBase
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `xmssTree`: the WOTS⁺ digits

`Xmss.digits` stores the high and the low half of each of the `n` bytes of
the message at `oMsg` (`dmem`), adding them up in `edx` (`dsum`), then the
three base-16 digits of the checksum `30n − Σ` (`cmem`), and sets `esi` to 0
(`digits_wp`). Those are the WOTS⁺ digits of the message (`digits_val`,
from `wotsDigits_eq`); only the 128 bytes at `oDigits` change
(`digits_frame`). Its taint check, for `n` of 16 and 32 (`digits_taint`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.XmssT

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (nibbles csumDigits)

/-! ## The memory the digits leave -/

/-- Byte `b` of the message. -/
def msgByte (m : Mem) (S : Addr) (b : Nat) : Nat := (m (at' S (Layout.oMsg + b))).toNat

/-- The memory after the digits of the first `b` bytes. -/
def dmem (m : Mem) (S : Addr) : Nat → Mem
  | 0 => m
  | b + 1 => ((dmem m S b).writeW (at' S (Layout.oDigits + 2 * b)) (BitVec.ofNat 8 (msgByte m S b / 16))).writeW
      (at' S (Layout.oDigits + 2 * b + 1)) (BitVec.ofNat 8 (msgByte m S b % 16))

/-- The sum of the digits of the first `b` bytes. -/
def dsum (m : Mem) (S : Addr) : Nat → Nat
  | 0 => 0
  | b + 1 => dsum m S b + (msgByte m S b / 16 + msgByte m S b % 16)

/-- The memory after the checksum's digits, for the checksum `cs`. -/
def cmem (m : Mem) (S : Addr) (n cs : Nat) : Mem :=
  (((dmem m S n).writeW (at' S (Layout.oDigits + 2 * n)) (BitVec.ofNat 8 (cs / 256 % 16))).writeW
      (at' S (Layout.oDigits + 2 * n + 1)) (BitVec.ofNat 8 (cs / 16 % 16))).writeW
    (at' S (Layout.oDigits + 2 * n + 2)) (BitVec.ofNat 8 (cs % 16))

theorem writeB_other (m : Mem) {a x : Addr} (v : Byte) (h : x ≠ a) : (m.writeW a v) x = m x :=
  Mem.write_apply (by intro h'; apply h; bv_omega)

theorem writeB_self (m : Mem) (a : Addr) (v : Byte) : (m.writeW a v) a = v := by
  simp [Mem.writeW, Mem.write]

theorem ne_off (S : Addr) {a c : Nat} (ha : a < 65536) (hc : c < 65536) (h : a ≠ c) :
    at' S a ≠ at' S c := Offset.add_ofNat_ne S (by omega_arith) (by omega_arith) h

theorem dmem_other (m : Mem) (S : Addr) {o : Nat} (ho : o < 65536) :
    ∀ b, b ≤ 64 → (o < Layout.oDigits ∨ Layout.oDigits + 2 * b ≤ o) → dmem m S b (at' S o) = m (at' S o)
  | 0, _, _ => rfl
  | b + 1, hb, h => by
    simp only [dmem]
    rw [writeB_other _ _ (ne_off S ho (by rw [eDig]; omega_arith) (by omega_arith)),
      writeB_other _ _ (ne_off S ho (by rw [eDig]; omega_arith) (by omega_arith)),
      dmem_other m S ho b (by omega_arith) (by omega_arith)]

theorem msgByte_dmem (m : Mem) (S : Addr) {b q : Nat} (hb : b ≤ 64) (hq : q < 64) :
    (dmem m S b (at' S (Layout.oMsg + q))).toNat = msgByte m S q := by
  rw [dmem_other m S (by rw [eMsg]; omega_arith) b hb (by rw [eMsg, eDig]; omega_arith)]
  rfl

/-- Digit `j` of the first bytes. -/
def nibD (m : Mem) (S : Addr) (j : Nat) : Nat :=
  if j % 2 = 0 then msgByte m S (j / 2) / 16 else msgByte m S (j / 2) % 16

theorem dmem_digit (m : Mem) (S : Addr) : ∀ b, b ≤ 64 → ∀ j < 2 * b,
    dmem m S b (at' S (Layout.oDigits + j)) = BitVec.ofNat 8 (nibD m S j)
  | 0, _, j, hj => absurd hj (by omega_arith)
  | b + 1, hb, j, hj => by
    simp only [dmem]
    by_cases h1 : j = 2 * b + 1
    · subst h1; rw [← Nat.add_assoc, writeB_self]; simp only [nibD]; rw [ite_eq_right (by omega_arith)]
      congr 3; omega_arith
    · rw [writeB_other _ _ (ne_off S (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith) (by omega_arith))]
      by_cases h0 : j = 2 * b
      · subst h0; rw [writeB_self]; simp only [nibD]; rw [ite_eq_left (by omega_arith)]; congr 3; omega_arith
      · rw [writeB_other _ _ (ne_off S (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith) (by omega_arith)),
          dmem_digit m S b (by omega_arith) j (by omega_arith)]

theorem dsum_le (m : Mem) (S : Addr) : ∀ b, dsum m S b ≤ 30 * b
  | 0 => Nat.le_refl _
  | b + 1 => by
    have := dsum_le m S b
    have := (m (at' S (Layout.oMsg + b))).isLt
    simp only [dsum, msgByte]; omega_arith

/-! ## The values -/

theorem hi32 (x : Byte) : (x.setWidth 32 >>> 4 : BitVec 32) = BitVec.ofNat 32 (x.toNat / 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega_arith

theorem lo32 (x : Byte) : (x.setWidth 32 &&& 15 : BitVec 32) = BitVec.ofNat 32 (x.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (15 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := x.isLt; omega_arith

theorem setw8 (v : Nat) : (BitVec.ofNat 32 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd v (by decide)

theorem shr_ofNat (v k : Nat) (hv : v < 2 ^ 32) : (BitVec.ofNat 32 v >>> k : BitVec 32) = BitVec.ofNat 32 (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

theorem and15 (v : Nat) (hv : v < 2 ^ 32) : (BitVec.ofNat 32 v &&& 15 : BitVec 32) = BitVec.ofNat 32 (v % 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (15 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
  omega_arith

/-! ## The code -/

section Code
variable {S32 : BitVec 32} (hfit : S32.toNat + 65536 ≤ 2 ^ 32)
include hfit

/-- The digits of byte `b`, from the memory after those before it. -/
theorem byte_wp (m : Mem) (b : Nat) (hb : b < 64) {is : List Instr} {s : State} {Q : State → Prop}
    (hbx : s.gpr .ebx = S32) (hm : s.mem = dmem m (S32.setWidth 64) b)
    (hdx : s.gpr .edx = BitVec.ofNat 32 (dsum m (S32.setWidth 64) b))
    (hw : (⟨S32.setWidth 64, 65536⟩ : Region) ∈ s.wr)
    (k : ∀ s', s'.mem = dmem m (S32.setWidth 64) (b + 1) →
      s'.gpr .edx = BitVec.ofNat 32 (dsum m (S32.setWidth 64) (b + 1)) →
      (∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Xmss.digitByte b ++ is)) s Q := by
  simp only [Impl.SlhDsa.X86.Xmss.digitByte, Impl.SlhDsa.X86.at_, List.cons_append, List.nil_append]
  have aM : addr S32 (Layout.oMsg + b) = at' (S32.setWidth 64) (Layout.oMsg + b) :=
    addr_scr hfit (by rw [eMsg]; omega_arith)
  have a0 : addr S32 (Layout.oDigits + 2 * b) = at' (S32.setWidth 64) (Layout.oDigits + 2 * b) :=
    addr_scr hfit (by rw [eDig]; omega_arith)
  have a1 : addr S32 (Layout.oDigits + 2 * b + 1) = at' (S32.setWidth 64) (Layout.oDigits + 2 * b + 1) :=
    addr_scr hfit (by rw [eDig]; omega_arith)
  have hx : (s.mem (at' (S32.setWidth 64) (Layout.oMsg + b))).toNat = msgByte m (S32.setWidth 64) b := by
    rw [hm]; exact msgByte_dmem m _ (by omega_arith) hb
  refine wp_movzx8 hbx (by rw [aM]; exact in_scr' hw (by rw [eMsg]; omega_arith)) fun s₁ u₁ => ?_
  refine wp_mov fun s₂ u₂ => wp_shr (by decide) fun s₃ u₃ _ => ?_
  have b₃ : s₃.gpr .ebx = S32 := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hbx]
  have w₃ : s₃.wr = s.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  refine wp_store8 b₃ (by rw [a0, w₃]; exact in_scr hw (by rw [eDig]; omega_arith)) fun s₄ u₄ => ?_
  refine wp_andi fun s₅ u₅ => ?_
  have b₅ : s₅.gpr .ebx = S32 := by rw [u₅.other _ (by decide), u₄.gpr, b₃]
  have w₅ : s₅.wr = s.wr := by rw [u₅.wr, u₄.wr, w₃]
  refine wp_store8 b₅ (by rw [a1, w₅]; exact in_scr hw (by rw [eDig]; omega_arith)) fun s₆ u₆ => ?_
  refine wp_add fun s₇ u₇ _ => wp_add fun s₈ u₈ _ => ?_
  -- the values
  have e₃ : s₃.gpr .eax = BitVec.ofNat 32 (msgByte m (S32.setWidth 64) b / 16) := by
    rw [u₃.gpr, u₂.other _ (by decide), u₁.gpr, aM, hi32, hx]
  have e₅ : s₅.gpr .ecx = BitVec.ofNat 32 (msgByte m (S32.setWidth 64) b % 16) := by
    rw [u₅.gpr, u₄.gpr, u₃.other _ (by decide), u₂.gpr, u₁.gpr, aM, lo32, hx]
  refine k s₈ ?_ ?_ (fun r h₁ h₂ h₃ => ?_) ?_ ?_
  · rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, hm, a0, a1]
    show _ = ((dmem m _ b).writeW _ _).writeW _ _
    rw [show Reg8.reg .al = .eax from rfl, show Reg8.reg .cl = .ecx from rfl, e₃, e₅, setw8, setw8]
  · rw [u₈.gpr, u₇.gpr, u₇.other .ecx (by decide), u₆.gpr, e₅, u₅.other .edx (by decide),
      u₅.other .eax (by decide), u₄.gpr, e₃, u₃.other .edx (by decide), u₂.other .edx (by decide),
      u₁.other .edx (by decide), hdx, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    simp only [dsum]; rw [Nat.add_assoc]
  · rw [u₈.other _ h₃, u₇.other _ h₃, u₆.gpr, u₅.other _ h₂, u₄.gpr, u₃.other _ h₁, u₂.other _ h₂, u₁.other _ h₁]
  · rw [u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [u₈.wr, u₇.wr, u₆.wr, w₅]

/-- The digits of bytes `b` to `b + c - 1`. -/
theorem bytes_wp (m : Mem) (n : Nat) (hn : n ≤ 32) :
    ∀ c b, b + c = n → ∀ {s : State} {is : List Instr} {Q : State → Prop},
      s.gpr .ebx = S32 → s.mem = dmem m (S32.setWidth 64) b →
      s.gpr .edx = BitVec.ofNat 32 (dsum m (S32.setWidth 64) b) → (⟨S32.setWidth 64, 65536⟩ : Region) ∈ s.wr →
      (∀ s', s'.mem = dmem m (S32.setWidth 64) n → s'.gpr .edx = BitVec.ofNat 32 (dsum m (S32.setWidth 64) n) →
        (∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
        WP isa (.block is) s' Q) →
      WP isa (.block ((List.range' b c).flatMap Impl.SlhDsa.X86.Xmss.digitByte ++ is)) s Q
  | 0, b, hbc, s, is, Q, _, hm, hdx, _, k => by
    obtain rfl : b = n := by omega_arith
    exact k s hm hdx (fun _ _ _ _ => rfl) rfl rfl
  | c + 1, b, hbc, s, is, Q, hbx, hm, hdx, hw, k => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    refine byte_wp hfit m b (by omega_arith) hbx hm hdx hw fun s' hm' hdx' hk hrd hwr => ?_
    refine bytes_wp m n hn c (b + 1) (by omega_arith) (by rw [hk _ (by decide) (by decide) (by decide), hbx]) hm'
      hdx' (by rw [hwr]; exact hw) fun s'' a b' c' d e => k s'' a b'
        (fun r h₁ h₂ h₃ => by rw [c' r h₁ h₂ h₃, hk r h₁ h₂ h₃]) (by rw [d, hrd]) (by rw [e, hwr])

/-- `Xmss.digits`: the digits of the `n` bytes at `oMsg` and of the
checksum at `oDigits`, and `esi` zero; only `eax`, `ecx`, `edx` and `esi`
change. -/
theorem digits_wp (L : Layout) (hn : L.n ≤ 32) {s : State} {Q : State → Prop} (hbx : s.gpr .ebx = S32)
    (hw : (⟨S32.setWidth 64, 65536⟩ : Region) ∈ s.wr)
    (k : ∀ s', s'.mem = cmem s.mem (S32.setWidth 64) L.n (30 * L.n - dsum s.mem (S32.setWidth 64) L.n) →
      s'.gpr .esi = 0 → (∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → r ≠ .esi → s'.gpr r = s.gpr r) →
      s'.rd = s.rd → s'.wr = s.wr → Q s') :
    WP isa (.block (Impl.SlhDsa.X86.Xmss.digits L)) s Q := by
  simp only [Impl.SlhDsa.X86.Xmss.digits, Impl.SlhDsa.X86.at_, List.range_eq_range']
  refine wp_movi fun s₁ u₁ => ?_
  refine bytes_wp hfit s.mem L.n hn L.n 0 (by omega_arith) (by rw [u₁.other _ (by decide), hbx])
    (by rw [u₁.mem]; rfl) (by rw [u₁.gpr]; rfl) (by rw [u₁.wr]; exact hw) fun s₂ hm₂ hd₂ hk₂ hrd₂ hwr₂ => ?_
  have hcs := dsum_le s.mem (S32.setWidth 64) L.n
  obtain ⟨cs, ecs⟩ : ∃ cs, cs = 30 * L.n - dsum s.mem (S32.setWidth 64) L.n := ⟨_, rfl⟩
  have hcs' : cs < 2 ^ 32 := by omega_arith
  have b₂ : s₂.gpr .ebx = S32 := by rw [hk₂ _ (by decide) (by decide) (by decide), u₁.other _ (by decide), hbx]
  have w₂ : (⟨S32.setWidth 64, 65536⟩ : Region) ∈ s₂.wr := by rw [hwr₂, u₁.wr]; exact hw
  have ad : ∀ i < 3, addr S32 (Layout.oDigits + 2 * L.n + i) = at' (S32.setWidth 64) (Layout.oDigits + 2 * L.n + i) :=
    fun i hi => addr_scr hfit (by rw [eDig]; omega_arith)
  have ad0 := ad 0 (by decide); rw [Nat.add_zero] at ad0
  refine wp_movi fun s₃ u₃ => wp_sub fun s₄ u₄ _ => ?_
  have e₄ : s₄.gpr .ecx = BitVec.ofNat 32 cs := by
    rw [u₄.gpr, u₃.gpr, u₃.other _ (by decide), hd₂, show (15 * 2 * L.n) = 30 * L.n by omega_arith,
      sub_ofNat (by omega_arith), ecs]
  refine wp_mov fun s₅ u₅ => wp_shr (by decide) fun s₆ u₆ _ => wp_andi fun s₇ u₇ => ?_
  have e₇ : s₇.gpr .eax = BitVec.ofNat 32 (cs / 256 % 16) := by
    rw [u₇.gpr, u₆.gpr, u₅.gpr, e₄, shr_ofNat _ _ hcs', and15 _ (by omega_arith)]
  have b₇ : s₇.gpr .ebx = S32 := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), b₂]
  have w₇ : (⟨S32.setWidth 64, 65536⟩ : Region) ∈ s₇.wr := by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr]; exact w₂
  refine wp_store8 b₇ (by rw [ad0]; exact in_scr w₇ (by rw [eDig]; omega_arith)) fun s₈ u₈ => ?_
  refine wp_mov fun s₉ u₉ => wp_shr (by decide) fun s₁₀ u₁₀ _ => wp_andi fun s₁₁ u₁₁ => ?_
  have e₉ : s₈.gpr .ecx = BitVec.ofNat 32 cs := by
    rw [u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), e₄]
  have e₁₁ : s₁₁.gpr .eax = BitVec.ofNat 32 (cs / 16 % 16) := by
    rw [u₁₁.gpr, u₁₀.gpr, u₉.gpr, e₉, shr_ofNat _ _ hcs', and15 _ (by omega_arith)]
  have b₁₁ : s₁₁.gpr .ebx = S32 := by
    rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, b₇]
  have w₁₁ : (⟨S32.setWidth 64, 65536⟩ : Region) ∈ s₁₁.wr := by rw [u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr]; exact w₇
  refine wp_store8 b₁₁ (by rw [ad 1 (by decide)]; exact in_scr w₁₁ (by rw [eDig]; omega_arith)) fun s₁₂ u₁₂ => ?_
  refine wp_mov fun s₁₃ u₁₃ => wp_andi fun s₁₄ u₁₄ => ?_
  have e₁₄ : s₁₄.gpr .eax = BitVec.ofNat 32 (cs % 16) := by
    rw [u₁₄.gpr, u₁₃.gpr, u₁₂.gpr, u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), e₉,
      and15 _ hcs']
  have b₁₄ : s₁₄.gpr .ebx = S32 := by rw [u₁₄.other _ (by decide), u₁₃.other _ (by decide), u₁₂.gpr, b₁₁]
  have w₁₄ : (⟨S32.setWidth 64, 65536⟩ : Region) ∈ s₁₄.wr := by rw [u₁₄.wr, u₁₃.wr, u₁₂.wr]; exact w₁₁
  refine wp_store8 b₁₄ (by rw [ad 2 (by decide)]; exact in_scr w₁₄ (by rw [eDig]; omega_arith)) fun s₁₅ u₁₅ => ?_
  refine wp_movi fun s₁₆ u₁₆ => WP.block_nil (k s₁₆ ?_ u₁₆.gpr (fun r h₁ h₂ h₃ h₄ => ?_) ?_ ?_)
  · rw [u₁₆.mem, u₁₅.mem, u₁₄.mem, u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem,
      u₄.mem, u₃.mem, hm₂, ad0, ad 1 (by decide), ad 2 (by decide), show Reg8.reg .al = .eax from rfl, e₇, e₁₄,
      e₁₁, setw8, setw8, setw8, ← ecs]
    rfl
  · rw [u₁₆.other _ h₄, u₁₅.gpr, u₁₄.other _ h₁, u₁₃.other _ h₁, u₁₂.gpr, u₁₁.other _ h₁, u₁₀.other _ h₁,
      u₉.other _ h₁, u₈.gpr, u₇.other _ h₁, u₆.other _ h₁, u₅.other _ h₁, u₄.other _ h₂, u₃.other _ h₂,
      hk₂ r h₁ h₂ h₃, u₁.other _ h₃]
  · rw [u₁₆.rd, u₁₅.rd, u₁₄.rd, u₁₃.rd, u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd,
      u₃.rd, hrd₂, u₁.rd]
  · rw [u₁₆.wr, u₁₅.wr, u₁₄.wr, u₁₃.wr, u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr,
      u₃.wr, hwr₂, u₁.wr]

end Code

/-! ## The digits' values -/

theorem nibbles_succ (X : List Byte) (n : Nat) :
    nibbles X (n + 1) = nibbles X n ++ [(X.getD n 0).toNat / 16, (X.getD n 0).toNat % 16] := by
  simp only [nibbles, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem nibbles_length (X : List Byte) : ∀ n, (nibbles X n).length = 2 * n
  | 0 => rfl
  | n + 1 => by
    rw [nibbles_succ, List.length_append, nibbles_length X n, List.length_cons, List.length_cons, List.length_nil]
    omega_arith

theorem nibbles_getD (X : List Byte) : ∀ n, ∀ c < 2 * n, (nibbles X n).getD c 0 =
    if c % 2 = 0 then (X.getD (c / 2) 0).toNat / 16 else (X.getD (c / 2) 0).toNat % 16
  | 0, c, hc => absurd hc (by omega_arith)
  | n + 1, c, hc => by
    rw [nibbles_succ, List.getD_eq_getElem?_getD]
    by_cases h : c < 2 * n
    · rw [List.getElem?_append_left (by rw [nibbles_length]; exact h), ← List.getD_eq_getElem?_getD,
        nibbles_getD X n c h]
    · rw [List.getElem?_append_right (by rw [nibbles_length]; omega_arith), nibbles_length]
      rcases (show c = 2 * n ∨ c = 2 * n + 1 by omega_arith) with rfl | rfl
      · rw [Nat.sub_self, ite_eq_left (by omega_arith), show 2 * n / 2 = n by omega_arith]; rfl
      · rw [show 2 * n + 1 - 2 * n = 1 by omega_arith, ite_eq_right (by omega_arith),
          show (2 * n + 1) / 2 = n by omega_arith]; rfl

theorem nibbles_csum {m : Mem} {S : Addr} {M : List Byte} {N : Nat}
    (hM : ∀ b < N, (M.getD b 0).toNat = msgByte m S b) :
    ∀ n ≤ N, ((nibbles M n).map (fun mi => 15 - mi)).sum + dsum m S n = 30 * n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := nibbles_csum hM n (by omega_arith)
    have hb := hM n (by omega_arith)
    have := (M.getD n 0).isLt
    rw [nibbles_succ, List.map_append, List.sum_append, List.map_cons, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_cons, List.sum_nil]
    simp only [dsum]
    rw [hb] at this ⊢
    omega_arith

theorem bytesAt_msg (m : Mem) (S : Addr) {N b : Nat} (hb : b < N) :
    ((bytesAt m (at' S Layout.oMsg) N).getD b 0).toNat = msgByte m S b := by
  rw [Proof.MlKem.bytesAt_getD _ _ hb, at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl

theorem toNat_ofNat8 {v : Nat} (h : v < 256) : (BitVec.ofNat 8 v).toNat = v := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The digits `Xmss.digits` leaves at `oDigits`: the WOTS⁺ digits of the
`n` bytes at `oMsg`. -/
theorem digits_val {p : Params} (hp : PS p) (m : Mem) (S : Addr) :
    ∀ c < p.len, ((cmem m S p.n (30 * p.n - dsum m S p.n)) (at' S (Layout.oDigits + c))).toNat =
      (wotsDigits p (bytesAt m (at' S Layout.oMsg) p.n)).getD c 0 := by
  intro c hc
  have hn32 := hp.n32
  have hl := hp.len
  have hd := dsum_le m S p.n
  have hcs := nibbles_csum (m := m) (S := S) (N := p.n) (fun b hb => bytesAt_msg m S hb) p.n (Nat.le_refl _)
  rw [Proof.SlhDsa.wotsDigits_eq p hp.lgw hp.nv, List.getD_eq_getElem?_getD]
  simp only [cmem]
  by_cases h : c < 2 * p.n
  · rw [writeB_other _ _ (ne_off S (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith) (by omega_arith)),
      writeB_other _ _ (ne_off S (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith) (by omega_arith)),
      writeB_other _ _ (ne_off S (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith) (by omega_arith)),
      dmem_digit m S p.n (by omega_arith) c h, List.getElem?_append_left (by rw [nibbles_length]; exact h),
      ← List.getD_eq_getElem?_getD, nibbles_getD _ _ c h, bytesAt_msg m S (by omega_arith)]
    have hlt : nibD m S c < 256 := by
      have := (m (at' S (Layout.oMsg + c / 2))).isLt
      simp only [nibD, msgByte]; split <;> omega_arith
    rw [toNat_ofNat8 hlt]
    rfl
  · rw [List.getElem?_append_right (by rw [nibbles_length]; omega_arith), nibbles_length]
    have e : ((nibbles (bytesAt m (at' S Layout.oMsg) p.n) p.n).map fun mi => 15 - mi).sum =
        30 * p.n - dsum m S p.n := by omega_arith
    rw [e]
    rcases (show c - 2 * p.n = 0 ∨ c - 2 * p.n = 1 ∨ c - 2 * p.n = 2 by omega_arith) with h3 | h3 | h3
    · rw [writeB_other _ _ (ne_off S (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith) (by omega_arith)),
        writeB_other _ _ (ne_off S (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith) (by omega_arith)),
        show Layout.oDigits + c = Layout.oDigits + 2 * p.n by omega_arith, writeB_self, h3,
        toNat_ofNat8 (by omega_arith)]
      rfl
    · rw [writeB_other _ _ (ne_off S (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith) (by omega_arith)),
        show Layout.oDigits + c = Layout.oDigits + 2 * p.n + 1 by omega_arith, writeB_self, h3,
        toNat_ofNat8 (by omega_arith)]
      rfl
    · rw [show Layout.oDigits + c = Layout.oDigits + 2 * p.n + 2 by omega_arith, writeB_self, h3,
        toNat_ofNat8 (by omega_arith)]
      rfl

theorem frame_dmem (m : Mem) (S : Addr) : ∀ b, b ≤ 32 →
    Frame [⟨at' S Layout.oDigits, 128⟩] m (dmem m S b)
  | 0, _ => Frame.refl _ _
  | b + 1, hb => by
    simp only [dmem]
    exact ((frame_dmem m S b (by omega_arith)).writeW (List.mem_singleton_self _) _
      (Offset.contains S (by omega_arith) (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith))).writeW
      (List.mem_singleton_self _) _ (Offset.contains S (by omega_arith) (by rw [eDig]; omega_arith)
        (by rw [eDig]; omega_arith))

/-- What `Xmss.digits` changes: the 128 bytes at `oDigits`. -/
theorem digits_frame (m : Mem) (S : Addr) {n : Nat} (hn : n ≤ 32) (cs : Nat) :
    Frame [⟨at' S Layout.oDigits, 128⟩] m (cmem m S n cs) := by
  simp only [cmem]
  have hc : ∀ i < 3, Region.Contains ⟨at' S Layout.oDigits, 128⟩ (at' S (Layout.oDigits + 2 * n + i)) (8 / 8) :=
    fun i hi => Offset.contains S (by omega_arith) (by rw [eDig]; omega_arith) (by rw [eDig]; omega_arith)
  have h0 := hc 0 (by decide); rw [Nat.add_zero] at h0
  exact (((frame_dmem m S n hn).writeW (List.mem_singleton_self _) _ h0).writeW (List.mem_singleton_self _) _
    (hc 1 (by decide))).writeW (List.mem_singleton_self _) _ (hc 2 (by decide))

/-! ## The taint checks -/

theorem digits_taint16 :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Xmss.digits ⟨16, 35⟩)) (.block [] 1024)).isSome =
      true := by
  taint_decide

theorem digits_taint32 :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Xmss.digits ⟨32, 67⟩)) (.block [] 1024)).isSome =
      true := by
  taint_decide

end VG.Proof.SlhDsa.X86.XmssT
