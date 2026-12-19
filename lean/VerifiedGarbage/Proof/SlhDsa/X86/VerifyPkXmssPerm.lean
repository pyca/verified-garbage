module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkXmssDig
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `xmssPk`: the table of chains

`permTable` writes the chains in the order of their digits, a byte each, to
`oPerm` (`permTable_piece`): sixteen passes over the chains, pass `d` putting
those whose digit is `d` at the next places (`permPre`). The places depend
on the digits, which are public.
-/

-- separate module: one stage of the proof of `xmssPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout)

theorem oPerm_eq : Impl.SlhDsa.X86.Verify.oPerm = 3040 := rfl

/-- `lo`, with the table's offset. -/
macro "lx" : tactic => `(tactic| ((try simp only [oPerm_eq]) <;> lo))

/-! ## The table's lists -/

/-- The table holds `L` from `oPerm`. -/
def TabOk (s₀ : State) (m : Mem) (L : List Nat) : Prop :=
  ∀ i < L.length, m (at' (scrA s₀) (Impl.SlhDsa.X86.Verify.oPerm + i)) = BitVec.ofNat 8 (L.getD i 0)

theorem permPre_succ (p : Params) (s₀ : State) (d c : Nat) :
    permPre p s₀ d (c + 1) = permPre p s₀ d c ++ if Dg p s₀ c = d then [c] else [] := by
  simp only [permPre, List.range_succ, List.filter_append, List.append_assoc]
  by_cases e : Dg p s₀ c = d <;> simp [e]

theorem permPre_next (p : Params) (s₀ : State) (d : Nat) : permPre p s₀ d p.len = permPre p s₀ (d + 1) 0 := by
  simp only [permPre, sortedBy, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.range_zero,
    List.filter_nil, List.append_nil]

theorem permPre_zero (p : Params) (s₀ : State) : permPre p s₀ 0 0 = [] := rfl

theorem permPre_16 (p : Params) (s₀ : State) : permPre p s₀ 16 0 = permL p s₀ := by
  simp only [permPre, permL, List.range_zero, List.filter_nil, List.append_nil]

theorem filter_range_le (f : Nat → Bool) {c L : Nat} (h : c ≤ L) :
    ((List.range c).filter f).length ≤ ((List.range L).filter f).length := by
  rw [show L = c + (L - c) by omega, List.range_add, List.filter_append, List.length_append]; omega

theorem permPre_length {p : Params} (s₀ : State) {d c : Nat} (hc : c ≤ p.len) :
    (permPre p s₀ d c).length ≤ p.len := by
  have h₁ := filter_lt_succ (Dg p s₀) d p.len
  have h₂ := filter_range_le (fun c' => decide (Dg p s₀ c' = d)) hc
  have h₃ := List.length_filter_le (fun c => decide (Dg p s₀ c < d + 1)) (List.range p.len)
  rw [List.length_range] at h₃
  rw [permPre, List.length_append, sortedBy_length']
  omega

/-! ## A step: chain `c` of pass `d` -/

theorem eq_bit {x d : Nat} (hx : x < 16) (hd : d < 16) :
    ((BitVec.ofNat 32 x ^^^ BitVec.ofNat 32 d) - 1) >>> 31 = BitVec.ofNat 32 (if x = d then 1 else 0) := by
  have : ∀ x d : Fin 16, ((BitVec.ofNat 32 x.val ^^^ BitVec.ofNat 32 d.val) - 1) >>> 31 =
      BitVec.ofNat 32 (if x.val = d.val then 1 else 0) := by decide
  exact this ⟨x, hx⟩ ⟨d, hd⟩

theorem byte32_ofNat {x : Nat} (hx : x < 256) : (BitVec.ofNat 8 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  rw [Proof.MlKem.X86.toNat_byte32, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega)]

theorem ofNat32_byte {x : Nat} (hx : x < 2 ^ 32) : (BitVec.ofNat 32 x).setWidth 8 = BitVec.ofNat 8 x := by
  rw [Proof.MlKem.X86.setWidth8_eq, toNat_ofNat_lt hx]

theorem permStep_ok {p : Params} {stk4 SL : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 SL s₀)
    (hb : Body p stk4 s₀ s) {d c : Nat} (hd : d < 16) (hc : c < p.len) (hdg : DigOk p s₀ s.mem)
    (hecx : s.gpr .ecx = BitVec.ofNat 32 d) (hedx : s.gpr .edx = BitVec.ofNat 32 c)
    (hesi : s.gpr .esi = BitVec.ofNat 32 (permPre p s₀ d c).length) :
    WP isa (.block (Impl.SlhDsa.X86.Verify.permStep p)) s (fun s' => Body p stk4 s₀ s' ∧
      s'.gpr .ecx = BitVec.ofNat 32 d ∧ s'.gpr .edx = BitVec.ofNat 32 (c + 1) ∧
      s'.gpr .esi = BitVec.ofNat 32 (permPre p s₀ d (c + 1)).length ∧ s'.zf = some (decide (c + 1 = p.len)) ∧
      s'.mem (at' (scrA s₀) (Impl.SlhDsa.X86.Verify.oPerm + (permPre p s₀ d c).length)) = BitVec.ofNat 8 c ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Impl.SlhDsa.X86.Verify.oPerm + (permPre p s₀ d c).length ∨
          Impl.SlhDsa.X86.Verify.oPerm + (permPre p s₀ d c).length + 1 ≤ x))) := by
  have hl := hx.len67
  have hL := permPre_length s₀ (d := d) (Nat.le_of_lt hc)
  obtain ⟨L, eL⟩ : ∃ L, L = (permPre p s₀ d c).length := ⟨_, rfl⟩
  rw [← eL] at hL hesi ⊢
  have hD := Dg_lt hx s₀ c
  simp only [Impl.SlhDsa.X86.Verify.permStep]
  refine wp_mov fun s₁ u₁ => wp_add fun s₂ u₂ _ => ?_
  have e₂ : s₂.gpr .eax = s₀.gpr .ebx + BitVec.ofNat 32 c := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), hb.ebx, hedx]
  have ha₂ : addr (s₂.gpr .eax) Layout.oDigits = at' (scrA s₀) (Layout.oDigits + c) := by
    rw [addr_scr h e₂ (by lx), Nat.add_comm]
  refine wp_movzx8 rfl (by rw [ha₂, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact inS' h hb (by lx)) fun s₃ u₃ => ?_
  rw [ha₂, u₂.mem, u₁.mem, hdg c hc, byte32_ofNat (by omega)] at u₃
  refine wp_xor fun s₄ u₄ => wp_subi fun s₅ u₅ _ _ => wp_shr (by decide) fun s₆ u₆ _ => ?_
  have e₆ : s₆.gpr .eax = BitVec.ofNat 32 (if Dg p s₀ c = d then 1 else 0) := by
    rw [u₆.gpr, u₅.gpr, u₄.gpr, u₃.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      hecx, eq_bit hD hd]
  have r₆ : ∀ r, r ≠ .eax → s₆.gpr r = s.gpr r := fun r hr => by
    rw [u₆.other _ hr, u₅.other _ hr, u₄.other _ hr, u₃.other _ hr]
    by_cases e : r = .eax
    · exact absurd e hr
    · rw [u₂.other _ hr, u₁.other _ hr]
  have m₆ : s₆.mem = s.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have b₆ : Body p stk4 s₀ s₆ := hb.regs (by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
    (by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) m₆ (r₆ _ (by decide)) (r₆ _ (by decide))
  refine wp_mov fun s₇ u₇ => wp_add fun s₈ u₈ _ => ?_
  have e₈ : s₈.gpr .edi = s₀.gpr .ebx + BitVec.ofNat 32 L := by
    rw [u₈.gpr, u₇.gpr, u₇.other _ (by decide), r₆ _ (by decide), r₆ _ (by decide), hb.ebx, hesi]
  have ha₈ : addr (s₈.gpr .edi) Impl.SlhDsa.X86.Verify.oPerm =
      at' (scrA s₀) (Impl.SlhDsa.X86.Verify.oPerm + L) := by
    rw [addr_scr h e₈ (by lx), Nat.add_comm]
  have b₈ : Body p stk4 s₀ s₈ := b₆.regs (by rw [u₈.rd, u₇.rd]) (by rw [u₈.wr, u₇.wr]) (by rw [u₈.mem, u₇.mem])
    (by rw [u₈.other _ (by decide), u₇.other _ (by decide)]) (by rw [u₈.other _ (by decide), u₇.other _ (by decide)])
  refine wp_store8 rfl (by rw [ha₈]; exact inS h b₈ (by lx)) fun s₉ u₉ => ?_
  have ed₈ : s₈.gpr .edx = BitVec.ofNat 32 c := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), r₆ _ (by decide), hedx]
  rw [ha₈, show Reg8.dl.reg = Reg.edx from rfl, ed₈, ofNat32_byte (by omega)] at u₉
  refine wp_add fun s₁₀ u₁₀ _ => wp_addi fun s₁₁ u₁₁ => wp_cmpi fun s₁₂ u₁₂ _ z₁₂ => WP.block_nil ?_
  have fr : Frame [⟨at' (scrA s₀) (Impl.SlhDsa.X86.Verify.oPerm + L), 1⟩] s.mem s₁₂.mem := by
    rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, m₆]; exact frame_writeB _ _ _
  have e₁₁ : s₁₁.gpr .edx = BitVec.ofNat 32 (c + 1) := by
    rw [u₁₁.gpr, u₁₀.other _ (by decide), u₉.gpr, ed₈, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      BitVec.ofNat_add_ofNat]
  refine ⟨hb.write (by rw [u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, b₈.rd, hb.rd])
      (by rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, b₈.wr, hb.wr])
      (by rw [u₁₂.gpr, u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, b₈.esp, hb.esp])
      (by rw [u₁₂.gpr, u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, b₈.ebx, hb.ebx]) fr
      fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact sub_f45 _ (by lx) (by lx),
    ?_, by rw [u₁₂.gpr, e₁₁], ?_, ?_, ?_, agree_frame1 fr (by lx)⟩
  · rw [u₁₂.gpr, u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, u₈.other _ (by decide),
      u₇.other _ (by decide), r₆ _ (by decide), hecx]
  · rw [u₁₂.gpr, u₁₁.other _ (by decide), u₁₀.gpr, u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide),
      r₆ _ (by decide), hesi, u₈.other _ (by decide), u₇.other _ (by decide), e₆, BitVec.ofNat_add_ofNat,
      permPre_succ, List.length_append, ← eL]
    by_cases e : Dg p s₀ c = d <;> simp [e]
  · rw [z₁₂, e₁₁, sub_beq (by omega) (by omega)]
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, writeB_self]

/-! ## The passes -/

/-- What `xmssPk` keeps from the digits on: the digits, and variable 0. -/
def XM (p : Params) (s₀ : State) (m : Mem) : Prop := DigOk p s₀ m ∧ V1 s₀ m 0 = BitVec.ofNat 32 0

theorem XM.agree {p : Params} {s₀ : State} {m m' : Mem} {P : Nat → Prop} (h : XM p s₀ m)
    (ha : SAgree (scrA s₀) m m' P) (hd : ∀ i < p.len, P (Layout.oDigits + i))
    (hv : ∀ i < 4, P (Layout.oVar 1 0 + i)) : XM p s₀ m' :=
  ⟨fun i hi => by rw [ha _ (hd i hi)]; exact h.1 i hi, by rw [V1, ha.word hv]; exact h.2⟩

/-- Before chain `c` of pass `d`. -/
def PI (p : Params) (stk4 : Nat) (d c : Nat) (s₀ s : State) : Prop :=
  Body p stk4 s₀ s ∧ XM p s₀ s.mem ∧ TabOk s₀ s.mem (permPre p s₀ d c) ∧ s.gpr .ecx = BitVec.ofNat 32 d ∧
    s.gpr .edx = BitVec.ofNat 32 c ∧ s.gpr .esi = BitVec.ofNat 32 (permPre p s₀ d c).length

theorem permStep_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx, .ecx, .edx, .esi]) (.block (Impl.SlhDsa.X86.Verify.permStep p))
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem permStep_piece {p : Params} {stk4 : Nat} (hx : XP p) {d c : Nat} (hd : d < 16) (hc : c < p.len) :
    Piece (XPre p stk4) (XPub p stk4) (PI p stk4 d c)
      (fun s₀ s => PI p stk4 d (c + 1) s₀ s ∧ isa.eval .ne s = some (decide (c + 1 < p.len)))
      (.block (Impl.SlhDsa.X86.Verify.permStep p)) := by
  have hl := hx.len67
  refine pieceSse [.ebx, .ecx, .edx, .esi] (fun s₀ s h₀ ⟨hb, hm, ht, he, hd', hs⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _, _, he, hd', hs⟩ ⟨hb', _, _, he', hd'', hs'⟩ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact xg_ebx hpb hb hb'
      · rw [he, he']
      · rw [hd', hd'']
      · rw [hs, hs', permPre_pub hpb]) (permStep_taint p)
  have hL := permPre_length s₀ (d := d) (Nat.le_of_lt hc)
  refine (permStep_ok hx h₀.base hb hd hc hm.1 he hd' hs).mono fun s' ⟨hb', he', hd'', hs', hz, hw, ha⟩ =>
    ⟨⟨hb', hm.agree ha (fun i hi => ⟨by lx, by lx⟩) (fun i hi => ⟨by lx, by lx⟩), fun i hi => ?_, he', hd'', hs'⟩, ?_⟩
  · rw [permPre_succ] at hi ⊢
    by_cases hi' : i < (permPre p s₀ d c).length
    · rw [getD_app_left hi', ha _ ⟨by lx, by lx⟩]; exact ht i hi'
    · by_cases e : Dg p s₀ c = d
      · simp only [e, ↓reduceIte, List.length_append, List.length_singleton] at hi ⊢
        obtain rfl : i = (permPre p s₀ d c).length := by omega
        rw [getD_app_right (Nat.le_refl _), Nat.sub_self, hw]; rfl
      · simp only [e, ↓reduceIte, List.append_nil] at hi; exact absurd hi hi'
  · show s'.zf.map (!·) = _
    rw [hz]
    by_cases e : c + 1 = p.len
    · rw [decide_eq_true e, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false e, decide_eq_true (by omega)]; rfl

/-- Before pass `d`. -/
def OI (p : Params) (stk4 : Nat) (d : Nat) (s₀ s : State) : Prop :=
  Body p stk4 s₀ s ∧ XM p s₀ s.mem ∧ TabOk s₀ s.mem (permPre p s₀ d 0) ∧ s.gpr .ecx = BitVec.ofNat 32 d ∧
    s.gpr .esi = BitVec.ofNat 32 (permPre p s₀ d 0).length

theorem passEnd_taint :
    (VG.X86.sseTaint.check (τr [.ecx]) (.block [.alu .add .ecx (.imm 1), .alu .cmp .ecx (.imm 16)])
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem permDigit_piece {p : Params} {stk4 : Nat} (hx : XP p) {d : Nat} (hd : d < 16) :
    Piece (XPre p stk4) (XPub p stk4) (OI p stk4 d)
      (fun s₀ s => OI p stk4 (d + 1) s₀ s ∧ isa.eval .ne s = some (decide (d + 1 < 16)))
      (Impl.SlhDsa.X86.Verify.permDigit p) := by
  have hl := hx.len67; have hl1 : 0 < p.len := by have := hx.len; omega
  refine Piece.seq (B := PI p stk4 d 0)
    (pieceSse [] (fun s₀ s _ ⟨hb, hm, ht, he, hs⟩ => wp_movi fun s₁ u₁ => WP.block_nil
      ⟨hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)), by rw [u₁.mem]; exact hm,
        by rw [u₁.mem]; exact ht, by rw [u₁.other _ (by decide)]; exact he, u₁.gpr,
        by rw [u₁.other _ (by decide)]; exact hs⟩)
      (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr) (hc := .block [] 1) (by kernel_rfl)) ?_
  refine Piece.seq (Piece.loop (PI p stk4 d) hl1 fun c hc => permStep_piece hx hd hc) ?_
  refine pieceSse [.ecx] (fun s₀ s _ ⟨hb, hm, ht, he, _, hs⟩ => ?_)
    (fun s₀ s₀' s s' _ _ _ ⟨_, _, _, he, _⟩ ⟨_, _, _, he', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [he, he']) passEnd_taint
  refine wp_addi fun s₁ u₁ => wp_cmpi fun s₂ u₂ _ z₂ => WP.block_nil ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hb.regs (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.mem, u₁.mem])
      (by rw [u₂.gpr, u₁.other _ (by decide)]) (by rw [u₂.gpr, u₁.other _ (by decide)])
  · rw [u₂.mem, u₁.mem]; exact hm
  · rw [u₂.mem, u₁.mem, ← permPre_next]; exact ht
  · rw [u₂.gpr, u₁.gpr, he, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat]
  · rw [u₂.gpr, u₁.other _ (by decide), hs, permPre_next]
  · show s₂.zf.map (!·) = _
    rw [z₂, u₁.gpr, he, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat,
      show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl, sub_beq (by omega) (by decide)]
    by_cases e : d + 1 = 16
    · rw [decide_eq_true e, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false e, decide_eq_true (by omega)]; rfl

/-- The table: the chains in the order of their digits. -/
theorem permTable_piece {p : Params} {stk4 : Nat} (hx : XP p) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ XM p s₀ s.mem)
      (fun s₀ s => Body p stk4 s₀ s ∧ XM p s₀ s.mem ∧ TabOk s₀ s.mem (permL p s₀))
      (Impl.SlhDsa.X86.Verify.permTable p) := by
  refine Piece.seq (B := OI p stk4 0) (pieceSse [] (fun s₀ s _ ⟨hb, hm⟩ => wp_movi fun s₁ u₁ =>
      wp_movi fun s₂ u₂ => WP.block_nil ⟨hb.regs (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr])
        (by rw [u₂.mem, u₁.mem]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
        (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]), by rw [u₂.mem, u₁.mem]; exact hm,
        fun i hi => absurd hi (by rw [permPre_zero]; exact Nat.not_lt_zero _),
        by rw [u₂.other _ (by decide), u₁.gpr]; rfl, by rw [u₂.gpr, permPre_zero]; rfl⟩)
      (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr) (hc := .block [] 1) (by kernel_rfl)) ?_
  refine (Piece.loop (OI p stk4) (N := 16) (by decide) fun d hd => permDigit_piece hx hd).mono
    (fun _ _ _ h => h) fun s₀ s _ ⟨hb, hm, ht, _⟩ => ⟨hb, hm, by rw [← permPre_16]; exact ht⟩

end VG.Proof.SlhDsa.X86.VerifyPk
