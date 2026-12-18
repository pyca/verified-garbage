module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkXmss
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `xmssPk`: the digits

`Xmss.digits` writes the base-16 digits of the message and of its checksum
to `oDigits`, one byte each (`digits_ok`): the halves of the message's
bytes, high first, then the three digits of `Σ (15 - digit)`, as
`wotsDigits_eq` says the specification's are.
-/

-- separate module: one stage of the proof of `xmssPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (nibbles csumDigits)

/-! ## The digits as the code computes them -/

theorem getD_app_left {l l' : List Nat} {i : Nat} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {l l' : List Nat} {i : Nat} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem nibbles_succ (M : List Byte) (n : Nat) :
    nibbles M (n + 1) = nibbles M n ++ [(M.getD n 0).toNat / 16, (M.getD n 0).toNat % 16] := by
  simp only [nibbles, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem nibbles_length (M : List Byte) : ∀ n, (nibbles M n).length = 2 * n
  | 0 => rfl
  | n + 1 => by rw [nibbles_succ, List.length_append, nibbles_length M n]; simp; omega

theorem nibbles_getD (M : List Byte) (X : List Nat) :
    ∀ n q, q < n → (nibbles M n ++ X).getD (2 * q) 0 = (M.getD q 0).toNat / 16 ∧
      (nibbles M n ++ X).getD (2 * q + 1) 0 = (M.getD q 0).toNat % 16
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, q, h => by
    rw [nibbles_succ, List.append_assoc]
    by_cases hq : q < n
    · exact nibbles_getD M _ n q hq
    · obtain rfl : q = n := by omega
      constructor
      · rw [getD_app_right (l := nibbles M q) (by rw [nibbles_length]), nibbles_length, Nat.sub_self]; rfl
      · rw [getD_app_right (l := nibbles M q) (by rw [nibbles_length]; omega), nibbles_length,
          show 2 * q + 1 - 2 * q = 1 by omega]; rfl

/-- The sum of the digits of the first `b` bytes. -/
def nsum (M : List Byte) : Nat → Nat
  | 0 => 0
  | q + 1 => nsum M q + (M.getD q 0).toNat / 16 + (M.getD q 0).toNat % 16

theorem nsum_le (M : List Byte) : ∀ n, nsum M n ≤ 30 * n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := nsum_le M n; have := Nat.mod_lt (M.getD n 0).toNat (show 0 < 16 by decide)
    have := (M.getD n 0).isLt
    simp only [nsum]; omega

theorem csum_eq (M : List Byte) : ∀ n, ((nibbles M n).map fun d => 15 - d).sum = 30 * n - nsum M n
  | 0 => rfl
  | n + 1 => by
    have := nsum_le M n; have := Nat.mod_lt (M.getD n 0).toNat (show 0 < 16 by decide)
    have := (M.getD n 0).isLt
    rw [nibbles_succ, List.map_append, List.sum_append, csum_eq M n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nsum]; omega

theorem wotsDigits_x {p : Params} (hx : XP p) (M : List Byte) :
    wotsDigits p M = nibbles M p.n ++ csumDigits (30 * p.n - nsum M p.n) := by
  rw [Proof.SlhDsa.wotsDigits_eq p hx.w (by have := hx.n; omega), csum_eq]


theorem Dg_nib {p : Params} (hx : XP p) (s₀ : State) {q : Nat} (hq : q < p.n) :
    Dg p s₀ (2 * q) = ((msgS p s₀).getD q 0).toNat / 16 ∧ Dg p s₀ (2 * q + 1) = ((msgS p s₀).getD q 0).toNat % 16 := by
  simp only [Dg, wotsDigits_x hx]; exact nibbles_getD _ _ _ _ hq

theorem Dg_csum {p : Params} (hx : XP p) (s₀ : State) {j : Nat} (hj : j < 3) :
    Dg p s₀ (2 * p.n + j) = (csumDigits (30 * p.n - nsum (msgS p s₀) p.n)).getD j 0 := by
  simp only [Dg, wotsDigits_x hx]
  rw [getD_app_right (by rw [nibbles_length]; omega), nibbles_length, Nat.add_sub_cancel_left]

/-! ## A byte of the message -/

theorem byte_shr4 (x : Byte) : (x.setWidth 32 >>> 4).setWidth 8 = BitVec.ofNat 8 (x.toNat / 16) ∧
    (x.setWidth 32 >>> 4).toNat = x.toNat / 16 := by
  have h := Proof.MlKem.X86.toNat_shr (x.setWidth 32) 4
  rw [Proof.MlKem.X86.toNat_byte32] at h
  exact ⟨by rw [Proof.MlKem.X86.setWidth8_eq, h], h⟩

theorem byte_and15 (x : Byte) : (x.setWidth 32 &&& 15).setWidth 8 = BitVec.ofNat 8 (x.toNat % 16) ∧
    (x.setWidth 32 &&& 15).toNat = x.toNat % 16 := by
  have h := Proof.MlKem.X86.toNat_and_mask (x.setWidth 32) 4 (by decide)
  rw [Proof.MlKem.X86.toNat_byte32] at h
  exact ⟨by rw [Proof.MlKem.X86.setWidth8_eq, show (15 : BitVec 32) = BitVec.ofNat 32 (2 ^ 4 - 1) from rfl, h],
    by rw [show (15 : BitVec 32) = BitVec.ofNat 32 (2 ^ 4 - 1) from rfl, h]⟩

theorem frame_writeB (m : Mem) (a : Addr) (v : Byte) : Frame [⟨a, 1⟩] m (m.writeW a v) :=
  frame_writeW (w := 8) m a v

/-- The two digits of byte `q`. -/
theorem digitByte_ok {p : Params} {stk4 SL : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 SL s₀)
    (hb : Body p stk4 s₀ s) {q acc : Nat} (hq : q < p.n) (hacc : acc ≤ 30 * q)
    (hm : s.mem (at' (scrA s₀) (Layout.oMsg + q)) = (msgS p s₀).getD q 0)
    (hedx : s.gpr .edx = BitVec.ofNat 32 acc) :
    WP isa (.block (Impl.SlhDsa.X86.Xmss.digitByte q)) s (fun s' => Body p stk4 s₀ s' ∧
      s'.gpr .edx = BitVec.ofNat 32 (acc + ((msgS p s₀).getD q 0).toNat / 16 + ((msgS p s₀).getD q 0).toNat % 16) ∧
      s'.mem (at' (scrA s₀) (Layout.oDigits + 2 * q)) = BitVec.ofNat 8 (Dg p s₀ (2 * q)) ∧
      s'.mem (at' (scrA s₀) (Layout.oDigits + 2 * q + 1)) = BitVec.ofNat 8 (Dg p s₀ (2 * q + 1)) ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.oDigits + 2 * q ∨ Layout.oDigits + 2 * q + 2 ≤ x))) := by
  have hn := hx.n32
  obtain ⟨d₁, d₂⟩ := Dg_nib hx s₀ hq
  simp only [Impl.SlhDsa.X86.Xmss.digitByte]
  refine wp_movzx8 rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo)) fun s₁ u₁ => wp_mov fun s₂ u₂ => ?_
  refine wp_shr (by decide) fun s₃ u₃ _ => wp_store8 rfl ?_ fun s₄ u₄ => wp_andi fun s₅ u₅ => wp_store8 rfl ?_
    fun s₆ u₆ => wp_add fun s₇ u₇ _ => wp_add fun s₈ u₈ _ => WP.block_nil ?_
  · rw [u₃.wr, u₂.wr, u₁.wr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      addr_ebx h hb (by lo)]; exact inS h hb (by lo)
  · rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), addr_ebx h hb (by lo)]; exact inS h hb (by lo)
  obtain ⟨x, hxe⟩ : ∃ x, x = (msgS p s₀).getD q 0 := ⟨_, rfl⟩
  rw [← hxe] at d₁ d₂ ⊢
  have ex : s₁.gpr .eax = x.setWidth 32 := by rw [u₁.gpr, addr_ebx h hb (by lo), hm, hxe]
  have e₃ : s₃.gpr .eax = x.setWidth 32 >>> 4 := by rw [u₃.gpr, u₂.other _ (by decide), ex]
  have e₅ : s₅.gpr .ecx = x.setWidth 32 &&& 15 := by
    rw [u₅.gpr, u₄.gpr, u₃.other _ (by decide), u₂.gpr, ex]
  rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), addr_ebx h hb (by lo),
    show Reg8.al.reg = Reg.eax from rfl, e₃, (byte_shr4 x).1] at u₄
  rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
    addr_ebx h hb (by lo), show Reg8.cl.reg = Reg.ecx from rfl, e₅, (byte_and15 x).1] at u₆
  have m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have fr₄ : Frame [⟨at' (scrA s₀) (Layout.oDigits + 2 * q), 1⟩] s.mem s₄.mem := by
    rw [u₄.mem, m₃]; exact frame_writeB _ _ _
  have fr₆ : Frame [⟨at' (scrA s₀) (Layout.oDigits + 2 * q + 1), 1⟩] s₄.mem s₆.mem := by
    rw [u₆.mem, u₅.mem]; exact frame_writeB _ _ _
  have a₄ := agree_frame1 fr₄ (by lo)
  have a₆ := agree_frame1 fr₆ (by lo)
  have m₈ : s₈.mem = s₆.mem := by rw [u₈.mem, u₇.mem]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hb.write (by rw [u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
      (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr])
      (by rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.gpr,
        u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.gpr,
        u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
      (rs := [⟨at' (scrA s₀) (Layout.oDigits + 2 * q), 2⟩]) ?_ fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact sub_digits _ (by lo) (by lo)
    rw [m₈]
    have hs : ∀ o, Layout.oDigits + 2 * q ≤ o → o + 1 ≤ Layout.oDigits + 2 * q + 2 →
        ∀ r ∈ [(⟨at' (scrA s₀) o, 1⟩ : Region)], ∃ r' ∈ [(⟨at' (scrA s₀) (Layout.oDigits + 2 * q), 2⟩ : Region)],
          Region.Sub r r' := fun o h₁ h₂ r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ h₁ h₂⟩
    exact (fr₄.sub (hs _ (by omega) (by omega))).trans (fr₆.sub (hs _ (by omega) (by omega)))
  · have e5d : s₅.gpr .edx = BitVec.ofNat 32 acc := by
      rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hedx]
    have e5a : s₅.gpr .eax = x.setWidth 32 >>> 4 := by rw [u₅.other _ (by decide), u₄.gpr, e₃]
    rw [u₈.gpr, u₇.gpr, u₇.other _ (by decide), u₆.gpr, e5d, e5a, e₅]
    have h₁ := (byte_shr4 x).2; have h₂ := (byte_and15 x).2; have hxl := x.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h₁, h₂]
    omega
  · rw [m₈, a₆ _ ⟨by lo, by lo⟩, u₄.mem, writeB_self, d₁]
  · rw [m₈, u₆.mem, writeB_self, d₂]
  · have := a₄.trans a₆
    rw [m₈]
    exact this.mono fun x ⟨hx, h'⟩ => ⟨⟨hx, by omega⟩, hx, by omega⟩


/-! ## The message's digits, and the checksum's -/

theorem digitBytes_ok {p : Params} {stk4 SL : Nat} (hx : XP p) {s₀ : State} (h : Base p stk4 SL s₀) :
    ∀ b ≤ p.n, ∀ s, Body p stk4 s₀ s → s.gpr .edx = BitVec.ofNat 32 0 →
      (∀ q < p.n, s.mem (at' (scrA s₀) (Layout.oMsg + q)) = (msgS p s₀).getD q 0) →
      WP isa (.block ((List.range b).flatMap Impl.SlhDsa.X86.Xmss.digitByte)) s (fun s' => Body p stk4 s₀ s' ∧
        s'.gpr .edx = BitVec.ofNat 32 (nsum (msgS p s₀) b) ∧
        (∀ i < 2 * b, s'.mem (at' (scrA s₀) (Layout.oDigits + i)) = BitVec.ofNat 8 (Dg p s₀ i)) ∧
        SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
          (x + 1 ≤ Layout.oDigits ∨ Layout.oDigits + 2 * b ≤ x))) := by
  have hn := hx.n32
  intro b
  induction b with
  | zero => intro _ s hb he _; exact WP.block_nil ⟨hb, he, fun i hi => absurd hi (by omega), SAgree.refl _ _ _⟩
  | succ b ih =>
    intro hbn s hb he hm
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega) s hb he hm) fun s₁ ⟨b₁, e₁, d₁, a₁⟩ => ?_)
    refine (digitByte_ok hx h b₁ (q := b) (by omega) (nsum_le _ b)
      (by rw [a₁ _ ⟨by lo, by lo⟩]; exact hm b (by omega)) e₁).mono fun s' ⟨b', e', h₁, h₂, a'⟩ =>
      ⟨b', e', fun i hi => ?_, (a₁.trans a').mono fun x ⟨hx, h'⟩ => ⟨⟨hx, by omega⟩, hx, by omega⟩⟩
    by_cases c : i < 2 * b
    · rw [a' _ ⟨by lo, by lo⟩]; exact d₁ i c
    · by_cases c' : i = 2 * b
      · subst c'; exact h₁
      · rw [show i = 2 * b + 1 by omega]; exact h₂

/-- The checksum's digits. -/
def csumTail (p : Params) : List Instr :=
  [.mov .ecx (.imm (BitVec.ofNat 32 (15 * 2 * p.n))), .alu .sub .ecx (.reg .edx),
    .mov .eax (.reg .ecx), .shift .shr .eax 8, .alu .and .eax (.imm 15),
      .store8 (Impl.MlKem.X86.at_ .ebx (Layout.oDigits + 2 * p.n)) .al,
    .mov .eax (.reg .ecx), .shift .shr .eax 4, .alu .and .eax (.imm 15),
      .store8 (Impl.MlKem.X86.at_ .ebx (Layout.oDigits + 2 * p.n + 1)) .al,
    .mov .eax (.reg .ecx), .alu .and .eax (.imm 15),
      .store8 (Impl.MlKem.X86.at_ .ebx (Layout.oDigits + 2 * p.n + 2)) .al,
    .mov .esi (.imm 0)]

theorem csum_byte (c : Nat) (hc : c < 2 ^ 32) (k : Nat) :
    ((BitVec.ofNat 32 c >>> k) &&& 15).setWidth 8 = BitVec.ofNat 8 (c / 2 ^ k % 16) := by
  rw [Proof.MlKem.X86.setWidth8_eq, show (15 : BitVec 32) = BitVec.ofNat 32 (2 ^ 4 - 1) from rfl,
    Proof.MlKem.X86.toNat_and_mask _ 4 (by decide), Proof.MlKem.X86.toNat_shr, toNat_ofNat_lt hc]

theorem csum_byte0 (c : Nat) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 c &&& 15).setWidth 8 = BitVec.ofNat 8 (c % 16) := by
  have := csum_byte c hc 0
  rwa [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] at this

theorem csumTail_ok {p : Params} {stk4 SL : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 SL s₀)
    (hb : Body p stk4 s₀ s) (he : s.gpr .edx = BitVec.ofNat 32 (nsum (msgS p s₀) p.n)) :
    WP isa (.block (csumTail p)) s (fun s' => Body p stk4 s₀ s' ∧
      (∀ j < 3, s'.mem (at' (scrA s₀) (Layout.oDigits + 2 * p.n + j)) = BitVec.ofNat 8 (Dg p s₀ (2 * p.n + j))) ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.oDigits + 2 * p.n ∨ Layout.oDigits + 2 * p.n + 3 ≤ x))) := by
  have hn := hx.n32
  have hns := nsum_le (msgS p s₀) p.n
  obtain ⟨c, ec⟩ : ∃ c, c = 30 * p.n - nsum (msgS p s₀) p.n := ⟨_, rfl⟩
  have hc : c < 2 ^ 32 := by omega
  simp only [csumTail]
  refine wp_movi fun s₁ u₁ => wp_sub fun s₂ u₂ _ => ?_
  have e₂ : s₂.gpr .ecx = BitVec.ofNat 32 c := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), he, sub_ofNat (by omega), ec]
  have b₂ : Body p stk4 s₀ s₂ := hb.regs (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.mem, u₁.mem])
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
  have hin : ∀ {t : State}, t.wr = s₂.wr → t.gpr .ebx = s₂.gpr .ebx → ∀ j < 3,
      InRegions t.wr (addr (t.gpr .ebx) (Layout.oDigits + 2 * p.n + j)) 1 := fun hw hbx j hj => by
    rw [hw, hbx, addr_ebx h b₂ (by lo)]; exact inS h b₂ (by lo)
  refine wp_mov fun s₃ u₃ => wp_shr (by decide) fun s₄ u₄ _ => wp_andi fun s₅ u₅ => wp_store8 rfl ?_ fun s₆ u₆ => ?_
  · exact hin (by rw [u₅.wr, u₄.wr, u₃.wr]) (by rw [u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide)]) 0 (by decide)
  refine wp_mov fun s₇ u₇ => wp_shr (by decide) fun s₈ u₈ _ => wp_andi fun s₉ u₉ => wp_store8 rfl ?_ fun s₁₀ u₁₀ => ?_
  · exact hin (by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr]) (by rw [u₉.other _ (by decide),
      u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide)]) 1 (by decide)
  refine wp_mov fun s₁₁ u₁₁ => wp_andi fun s₁₂ u₁₂ => wp_store8 rfl ?_ fun s₁₃ u₁₃ => wp_movi fun s₁₄ u₁₄ =>
    WP.block_nil ?_
  · exact hin (by rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr])
      (by rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr, u₉.other _ (by decide),
      u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide)]) 2 (by decide)
  have g₂ : s₂.gpr .ebx = s.gpr .ebx := by rw [u₂.other _ (by decide), u₁.other _ (by decide)]
  have hbx : ∀ {t : State}, t.gpr .ebx = s₂.gpr .ebx → addr (t.gpr .ebx) = addr (s.gpr .ebx) := fun e => by
    rw [e, g₂]
  rw [hbx (by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide)]),
    addr_ebx h hb (by lo), show Reg8.al.reg = Reg.eax from rfl, u₅.gpr, u₄.gpr, u₃.gpr, e₂,
    csum_byte c hc 8] at u₆
  have c₆ : s₆.gpr .ecx = BitVec.ofNat 32 c := by
    rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), e₂]
  rw [hbx (by rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr,
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide)]),
    addr_ebx h hb (by lo), show Reg8.al.reg = Reg.eax from rfl, u₉.gpr, u₈.gpr, u₇.gpr, c₆, csum_byte c hc 4] at u₁₀
  have c₁₀ : s₁₀.gpr .ecx = BitVec.ofNat 32 c := by
    rw [u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), c₆]
  rw [hbx (by rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr, u₉.other _ (by decide),
      u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide)]),
    addr_ebx h hb (by lo), show Reg8.al.reg = Reg.eax from rfl, u₁₂.gpr, u₁₁.gpr, c₁₀, csum_byte0 c hc] at u₁₃
  have m₅ : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have m₉ : s₉.mem = s₆.mem := by rw [u₉.mem, u₈.mem, u₇.mem]
  have m₁₂ : s₁₂.mem = s₁₀.mem := by rw [u₁₂.mem, u₁₁.mem]
  rw [m₅] at u₆; rw [m₉] at u₁₀; rw [m₁₂] at u₁₃
  have fr₀ : Frame [⟨at' (scrA s₀) (Layout.oDigits + 2 * p.n), 1⟩] s.mem s₆.mem := by
    rw [u₆.mem]; exact frame_writeB _ _ _
  have fr₁ : Frame [⟨at' (scrA s₀) (Layout.oDigits + 2 * p.n + 1), 1⟩] s₆.mem s₁₀.mem := by
    rw [u₁₀.mem]; exact frame_writeB _ _ _
  have fr₂ : Frame [⟨at' (scrA s₀) (Layout.oDigits + 2 * p.n + 2), 1⟩] s₁₀.mem s₁₃.mem := by
    rw [u₁₃.mem]; exact frame_writeB _ _ _
  have a₀ := agree_frame1 fr₀ (by lo)
  have a₁ := agree_frame1 fr₁ (by lo)
  have a₂ := agree_frame1 fr₂ (by lo)
  have m₁₄ : s₁₄.mem = s₁₃.mem := u₁₄.mem
  have hs : ∀ o, Layout.oDigits + 2 * p.n ≤ o → o + 1 ≤ Layout.oDigits + 2 * p.n + 3 →
      ∀ r ∈ [(⟨at' (scrA s₀) o, 1⟩ : Region)], ∃ r' ∈ [(⟨at' (scrA s₀) (Layout.oDigits + 2 * p.n), 3⟩ : Region)],
        Region.Sub r r' := fun o h₁ h₂ r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub _ h₁ h₂⟩
  have hcd : csumDigits c = [c / 2 ^ 8 % 16, c / 2 ^ 4 % 16, c % 16] := rfl
  have fr : Frame [⟨at' (scrA s₀) (Layout.oDigits + 2 * p.n), 3⟩] s.mem s₁₄.mem := by
    rw [m₁₄]
    exact ((fr₀.sub (hs _ (by omega) (by omega))).trans (fr₁.sub (hs _ (by omega) (by omega)))).trans
      (fr₂.sub (hs _ (by omega) (by omega)))
  refine ⟨hb.write (by rw [u₁₄.rd, u₁₃.rd, u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd,
      u₂.rd, u₁.rd]) (by rw [u₁₄.wr, u₁₃.wr, u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr,
      u₃.wr, u₂.wr, u₁.wr])
      (by rw [u₁₄.other _ (by decide), u₁₃.gpr, u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr,
        u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide),
        u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₁₄.other _ (by decide), u₁₃.gpr, u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr,
        u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide),
        u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
      fr fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact sub_digits _ (by lo) (by lo),
    fun j hj => ?_, ?_⟩
  · rw [m₁₄, Dg_csum hx s₀ hj, ← ec, hcd]
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [a₂ _ ⟨by lo, by lo⟩, a₁ _ ⟨by lo, by lo⟩, u₆.mem, Nat.add_zero, writeB_self]; rfl
    · rw [a₂ _ ⟨by lo, by lo⟩, u₁₀.mem, writeB_self]; rfl
    · rw [u₁₃.mem, writeB_self]; rfl
  · rw [m₁₄]; exact ((a₀.trans a₁).trans a₂).mono fun x ⟨hx, h'⟩ => ⟨⟨⟨hx, by omega⟩, hx, by omega⟩, hx, by omega⟩


/-! ## The prologue of `xmssPk` -/

/-- The digits at `oDigits`. -/
def DigOk (p : Params) (s₀ : State) (m : Mem) : Prop :=
  ∀ i < p.len, m (at' (scrA s₀) (Layout.oDigits + i)) = BitVec.ofNat 8 (Dg p s₀ i)

theorem digitByte_fix (q : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx]) (Impl.SlhDsa.X86.Xmss.digitByte q) = some (τr [.ebx]) := by
  kernel_rfl

theorem xproTail_taint (p : Params) :
    (VG.X86.sseTaint.checkBlock (τr [.ebx]) (csumTail p ++ ([.mov .eax (.imm 0),
      .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr))).isSome = true := by
  kernel_rfl

theorem xpro_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block ((List.range p.n).flatMap Impl.SlhDsa.X86.Xmss.digitByte ++
      (csumTail p ++ ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr)))) (.block [] 1)).isSome = true := by
  rw [check_block]
  exact (congrArg Option.isSome (checkBlock_flatMap (A := VG.X86.sseTaint) digitByte_fix _ _)).trans (xproTail_taint p)

theorem xpro_eq (p : Params) : Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
    ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr) =
    ([.mov .edx (.imm 0)] : List Instr) ++ ((List.range p.n).flatMap Impl.SlhDsa.X86.Xmss.digitByte ++
      (csumTail p ++ ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr))) := by
  simp only [Impl.SlhDsa.X86.Xmss.digits, csumTail, List.cons_append, List.nil_append, List.append_assoc]; rfl

/-- `xmssPk`'s prologue: the digits, and group 0. -/
theorem xpro_piece {p : Params} {stk4 : Nat} (hx : XP p) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => s = P0 s₀)
      (fun s₀ s => Body p stk4 s₀ s ∧ DigOk p s₀ s.mem ∧ V1 s₀ s.mem 0 = BitVec.ofNat 32 0)
      (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
        ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr))) := by
  have hn := hx.n32; have hl := hx.len
  rw [xpro_eq]
  refine Piece.blockApp (Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ s.gpr .edx = BitVec.ofNat 32 0 ∧
      s.mem = (P0 s₀).mem)
    (pieceSse [] (fun s₀ s h₀ e => wp_movi fun s₁ u₁ => WP.block_nil ⟨?_, u₁.gpr, by rw [u₁.mem, e]⟩)
      (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr) (hc := .block [] 1) (by kernel_rfl)) ?_)
  · subst e; exact Base.P0_body.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, he, hm⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb')
    (xpro_taint p)
  have h := h₀.base
  have hmsg : ∀ q < p.n, s.mem (at' (scrA s₀) (Layout.oMsg + q)) = (msgS p s₀).getD q 0 := fun q hq => by
    have hsub : Region.Sub ⟨at' (scrA s₀) Layout.oMsg, p.n⟩ ⟨scrA s₀, scratchLen⟩ :=
      Offset.sub_base _ (by lo)
    have e := bytesAt_frame h.P0_frame (a := at' (scrA s₀) Layout.oMsg) (n := p.n) (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact ((h.R.stk_scr.sub_left h.frame_sub).sub_right hsub).symm) (by omega)
    rw [hm, msgS, ← e, bytesAt_getD _ _ hq, at', at']; exact congrArg _ (ofNat_add' _ _ _).symm
  refine WP.block_append (WP.mono (digitBytes_ok hx h p.n (Nat.le_refl _) s hb he hmsg) fun s₁ ⟨b₁, e₁, d₁, _⟩ => ?_)
  refine WP.block_append (WP.mono (csumTail_ok hx h b₁ e₁) fun s₂ ⟨b₂, d₂, a₂⟩ => ?_)
  refine wp_movi fun s₃ u₃ => wp_stm rfl (by rw [u₃.wr, u₃.other _ (by decide), addr_ebx h b₂ (by lo)]; exact inS h b₂ (by lo))
    fun s₄ u₄ => WP.block_nil ?_
  rw [u₃.other _ (by decide), addr_ebx h b₂ (by lo), u₃.gpr, u₃.mem] at u₄
  have fr : Frame [⟨at' (scrA s₀) (Layout.oVar 1 0), 4⟩] s₂.mem s₄.mem := by
    rw [u₄.mem]; exact frame_writeW (w := 32) _ _ _
  have a₄ := agree_frame1 fr (by lo)
  refine ⟨b₂.write (by rw [u₄.rd, u₃.rd]) (by rw [u₄.wr, u₃.wr]) (by rw [u₄.gpr, u₃.other _ (by decide)])
      (by rw [u₄.gpr, u₃.other _ (by decide)]) fr fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo),
    fun i hi => ?_, by rw [V1, u₄.mem, Mem.readW_writeW_self32]; rfl⟩
  rw [a₄ _ ⟨by lo, by lo⟩]
  by_cases c : i < 2 * p.n
  · rw [a₂ _ ⟨by lo, by lo⟩]; exact d₁ i c
  · have := d₂ (i - 2 * p.n) (by omega)
    rwa [show Layout.oDigits + 2 * p.n + (i - 2 * p.n) = Layout.oDigits + i by omega,
      show 2 * p.n + (i - 2 * p.n) = i by omega] at this

end VG.Proof.SlhDsa.X86.VerifyPk
