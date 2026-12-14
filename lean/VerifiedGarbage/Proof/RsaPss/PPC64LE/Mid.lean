module

public import VerifiedGarbage.Proof.RsaPss.PPC64LE.Pre
import VerifiedGarbage.Proof.RsaOaep.PPC64LE.View
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Mgf1.Bytes
public import VerifiedGarbage.Impl.RsaPss.PPC64LE
public import VerifiedGarbage.Proof.RsaOaep.PPC64LE.Base

/-!
# RSASSA-PSS verification on PPC64LE: after the public operation

Untrusted: everything here is checked by Lean. From an entry state `s`
(after the call, the entry with the memory after it): `Lay D s lN dN c`,
the encoding's parameters as numbers (`lo = lN`, `dbLen = dN`, `c`, with
`lN + dN + hLen + 1 = k`); `acc0_ok`: `acc0` replaces `EM`'s last byte by the
OR of the first checks (`accB`), which is zero exactly when they pass
(`accB_eq_zero`).
-/

@[expose] public section

namespace VG.Proof.RsaPss.PPC64LE

open VG VG.PPC64LE VG.Impl.RsaPss.PPC64LE
open VG.Impl.RsaOaep.PPC64LE (oEm oSt oDig oW oRsa)
open VG.Proof.RsaOaep.PPC64LE (Base Fits SC off off_off view view_w8 sc_in sc_inR sc_inW fx hiRegs kR)
open VG.Proof.RsaPkcs1Sig.PPC64LE (Only Keep MemTo wp_li wp_addi wp_subi wp_add wp_sub wp_and wp_or wp_xor wp_lbz
  wp_stb wp_nil)
open VG.Proof.Mgf1 (ifp ifn)

/-- The encoding's parameters, as numbers. -/
structure Lay (D : Nat) (s : State) (lN dN : Nat) (c : Byte) : Prop where
  F : Fits Sp s
  hlo : lo s = BitVec.ofNat 64 lN
  hdb : dbLen D s = BitVec.ofNat 64 dN
  hc : cm s = c.setWidth 64
  l1 : lN ≤ 1
  d1 : 1 ≤ dN
  hk : lN + dN + D + 1 = (s.gpr .r4).toNat
  k2 : (s.gpr .r4).toNat ≤ 1024
  D0 : 0 < D
  D64 : D ≤ 64
  dr : dR D s ∈ s.rd
  dsc : (dR D s).Disjoint (SC Sp s)
  dk : (kR s).Disjoint (dR D s)
  wd : (s.gpr .r7).toNat + D ≤ 2 ^ 64

/-- `p + a - b = p + (a - b)`. -/
theorem off_sub (p : Addr) {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    p + BitVec.ofNat 64 a - BitVec.ofNat 64 b = off p (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have := p.isLt
  simp only [off, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) ha, Nat.mod_eq_of_lt (a := b) (by omega_arith), Nat.mod_eq_of_lt (a := a - b) (by omega_arith)]
  omega_arith

theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := (BitVec.ofNat_toNat _ x).trans (BitVec.setWidth_eq _)

/-- The first checks: `EM`'s last byte against `0xbc`, the top bits of
`maskedDB`'s first byte, and the leading byte if `lo = 1`. -/
def accB (V : Nat → Byte) (lN : Nat) (c : Byte) (k : Nat) : Byte :=
  (V (k - 1) ^^^ 0xbc) ||| (V lN &&& (0xFF ^^^ c)) ||| (V 0 &&& if lN = 1 then 0xFF else 0)

theorem accB_eq_zero {V : Nat → Byte} {lN : Nat} {c : Byte} {k : Nat} :
    accB V lN c k = 0 ↔ V (k - 1) = 0xbc ∧ V lN &&& ~~~c = 0 ∧ (lN = 1 → V 0 = 0) := by
  have hn : (0xFF : Byte) ^^^ c = ~~~c := BitVec.allOnes_xor
  have h0 : (0 : Byte) = 0#8 := rfl
  rw [accB, hn, h0, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases h : lN = 1
  · rw [ifp h, show (0xFF : Byte) = BitVec.allOnes 8 from rfl, BitVec.and_allOnes]; simp [h]
  · rw [ifn h, BitVec.and_zero]; simp [h]

section
variable {D lN dN : Nat} {c : Byte} {s : State} (L : Lay D s lN dN c)
include L

/-- `acc0`: `EM`'s last byte replaced by `accB`. -/
theorem acc0_ok {t : State} (h : Base Sp (vP D) s t) :
    WP isa (.block acc0) t fun t' => Base Sp (vP D) s t' ∧ (∀ r ∈ Reg.r14 :: fx ++ hiRegs ++
        ([.r20, .r24, .r25, .r26, .r27, .r28, .r29] : List Reg), t'.gpr r = t.gpr r) ∧
      ∀ o < oRsa, view t'.mem (Sp s) o = if o = (s.gpr .r4).toNat - 1 then
        accB (view t.mem (Sp s)) lN c (s.gpr .r4).toNat else view t.mem (Sp s) o := by
  have F := L.F
  have hk := L.hk; have hk2 := L.k2; have hl := L.l1
  generalize hK : (s.gpr .r4).toNat = k at hk hk2
  have rd1 : ∀ {u : State} {o : Nat}, u.rd = t.rd → u.wr = t.wr → o < oRsa →
      InRegions (u.rd ++ u.wr) (off (Sp s) o) 1 := fun hr hw ho => by
    rw [hr, hw, h.wr]; exact sc_inR F (by omega_arith) _
  have aK : off (Sp s) (k - 1) = t.gpr .r14 + t.gpr .r15 - BitVec.ofNat 64 1 := by
    rw [h.r14, h.pk, ← ofNat_toNat (s.gpr .r4), hK, off_sub _ (by omega_arith) (by omega_arith)]
  simp only [acc0]
  refine wp_add fun t₁ o₁ e₁ => wp_subi fun t₂ o₂ e₂ => ?_
  have a₂ : t₂.gpr .r4 = off (Sp s) (k - 1) := by rw [e₂, e₁, aK]
  refine wp_lbz (a := off (Sp s) (k - 1)) (by rw [a₂, BitVec.add_zero])
    (rd1 ((o₂.rd.trans o₁.rd)) (o₂.wr.trans o₁.wr) (by unfold oRsa; omega_arith)) fun t₃ o₃ e₃ => ?_
  refine wp_li (by decide) fun t₄ o₄ e₄ => wp_xor fun t₅ o₅ e₅ => wp_add fun t₆ o₆ e₆ => ?_
  have k₆ : Only [.r4, .r5, .r6, .r7] t t₆ := (o₁.trans (o₂.trans (o₃.trans (o₄.trans (o₅.trans o₆))))).mono
  have a₆ : t₆.gpr .r7 = off (Sp s) lN := by
    rw [e₆, o₅.get .r14, o₄.get .r14, o₃.get .r14, o₂.get .r14, o₁.get .r14, h.r14, o₅.get .r17, o₄.get .r17,
      o₃.get .r17, o₂.get .r17, o₁.get .r17, h.plo, L.hlo]
  refine wp_lbz (a := off (Sp s) lN) (by rw [a₆, BitVec.add_zero]) (rd1 k₆.rd k₆.wr (by unfold oRsa; omega_arith))
    fun t₇ o₇ e₇ => ?_
  refine wp_li (by decide) fun t₈ o₈ e₈ => wp_xor fun t₉ o₉ e₉ => wp_and fun t₁₀ o₁₀ e₁₀ =>
    wp_or fun t₁₁ o₁₁ e₁₁ => ?_
  have k₁₁ : Only [.r4, .r5, .r6, .r7, .r8] t t₁₁ := (k₆.trans (o₇.trans (o₈.trans (o₉.trans (o₁₀.trans o₁₁))))).mono
  refine wp_lbz (a := off (Sp s) 0) (by rw [k₁₁.get .r14, h.r14]) (rd1 k₁₁.rd k₁₁.wr (by unfold oRsa; omega_arith))
    fun t₁₂ o₁₂ e₁₂ => ?_
  refine wp_li (by decide) fun t₁₃ o₁₃ e₁₃ => wp_sub fun t₁₄ o₁₄ e₁₄ => wp_and fun t₁₅ o₁₅ e₁₅ =>
    wp_or fun t₁₆ o₁₆ e₁₆ => ?_
  have k₁₆ : Only [.r4, .r5, .r6, .r7, .r8] t t₁₆ :=
    (k₁₁.trans (o₁₂.trans (o₁₃.trans (o₁₄.trans (o₁₅.trans o₁₆))))).mono
  have a₁₆ : t₁₆.gpr .r4 = off (Sp s) (k - 1) := by
    rw [o₁₆.get .r4, o₁₅.get .r4, o₁₄.get .r4, o₁₃.get .r4, o₁₂.get .r4, o₁₁.get .r4, o₁₀.get .r4, o₉.get .r4,
      o₈.get .r4, o₇.get .r4, o₆.get .r4, o₅.get .r4, o₄.get .r4, o₃.get .r4, a₂]
  refine wp_stb (a := off (Sp s) (k - 1)) (by rw [a₁₆, BitVec.add_zero])
    (by rw [k₁₆.wr, h.wr]; exact sc_inW F (by unfold oRsa; omega_arith)) fun w mw => wp_nil ?_
  -- The byte.
  have m₁₆ : t₁₆.mem = t.mem := k₁₆.mem
  have hb : (t₁₆.gpr .r5).setWidth 8 = accB (view t.mem (Sp s)) lN c k := by
    have v3 : t₂.mem (off (Sp s) (k - 1)) = view t.mem (Sp s) (k - 1) := by rw [o₂.mem, o₁.mem]; rfl
    have v7 : t₆.mem (off (Sp s) lN) = view t.mem (Sp s) lN := by rw [k₆.mem]; rfl
    have v12 : t₁₁.mem (off (Sp s) 0) = view t.mem (Sp s) 0 := by rw [k₁₁.mem]; rfl
    have c9 : t₈.gpr .r18 = c.setWidth 64 := by
      rw [o₈.get .r18, o₇.get .r18, k₆.get .r18, h.pc, L.hc]
    have l14 : t₁₃.gpr .r17 = BitVec.ofNat 64 lN := by
      rw [o₁₃.get .r17, o₁₂.get .r17, k₁₁.get .r17, h.plo, L.hlo]
    rw [e₁₆, o₁₅.get .r5, o₁₄.get .r5, o₁₃.get .r5, o₁₂.get .r5, e₁₁, o₁₀.get .r5, o₉.get .r5, o₈.get .r5,
      o₇.get .r5, o₆.get .r5, e₅, o₄.get .r5, e₃, v3, e₄, e₁₀, o₉.get .r6, o₈.get .r6, e₇, v7, e₉, e₈, c9, e₁₅,
      o₁₄.get .r6, o₁₃.get .r6, e₁₂, v12, e₁₄, e₁₃, l14]
    simp only [BitVec.setWidth_or, BitVec.setWidth_and, BitVec.setWidth_xor,
      BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 64 by decide), BitVec.setWidth_eq, accB]
    rcases (show lN = 0 ∨ lN = 1 by omega_arith) with rfl | rfl <;> rfl
  have hK : Keep [.r4, .r5, .r6, .r7, .r8] t w := (k₁₆.keep.trans mw.keep).mono
  refine ⟨h.keep F hK (R := [⟨off (Sp s) (k - 1), 1⟩]) (by
      rw [mw.mem, m₁₆]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact .inl (sc_in (by unfold oRsa; omega_arith))),
    fun r hr => by rw [mw.gpr, k₁₆.gpr r (by revert r; decide)], fun o ho => ?_⟩
  rw [mw.mem, m₁₆, view_w8 _ _ (by unfold oRsa; omega_arith) ho, hb]

end

/-- `hLen` from `k`, `lo` and `dbLen = k - lo - (hLen + 1)`. -/
theorem hlen_eq (k l : BitVec 64) (D : Nat) : k - l - (k - l - BitVec.ofNat 64 (D + 1)) - 1 = BitVec.ofNat 64 D := by
  generalize k - l = a
  generalize hb : BitVec.ofNat 64 (D + 1) = b
  have e : a - (a - b) = b := by
    conv => lhs; lhs; rw [← BitVec.sub_add_cancel a b]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [e, ← hb, ← BitVec.ofNat_add_ofNat]
  exact BitVec.add_sub_cancel _ _

/-- `dbLen` as the prologue computes it, `k - hLen - 1 - lo`. -/
theorem dbLen_eq (k l : BitVec 64) (D : Nat) : k - BitVec.ofNat 64 D - 1 - l = k - l - BitVec.ofNat 64 (D + 1) := by
  rw [← BitVec.ofNat_add_ofNat]; simp only [BitVec.sub_sub]; rw [BitVec.add_comm l]; rfl

/-- `hl d` puts `D` into `d` (not `r0` or `r21`), writing nothing else, from a state with `Base S vf s`. -/
def HLen (hl : Reg → List Instr) (S : State → Addr) (vf : State → Reg → BitVec 64) (s : State) (D : Nat) : Prop :=
  ∀ {u : State} {d : Reg} {is : List Instr} {Q : State → Prop}, d ≠ .r0 → d ≠ .r21 → Base S vf s u →
    (∀ u', Only [d] u u' → u'.gpr d = BitVec.ofNat 64 D → WP isa (.block is) u' Q) → WP isa (.block (hl d ++ is)) u Q

/-- `hl d` as a block of its own. -/
theorem HLen.blk {hl : Reg → List Instr} {S : State → Addr} {vf : State → Reg → BitVec 64} {s : State} {D : Nat}
    (HL : HLen hl S vf s D) {u : State} {d : Reg} {Q : State → Prop} (h0 : d ≠ .r0) (h21 : d ≠ .r21)
    (h : Base S vf s u) (k : ∀ u', Only [d] u u' → u'.gpr d = BitVec.ofNat 64 D → WP isa (.block []) u' Q) :
    WP isa (.block (hl d)) u Q := by
  rw [← List.append_nil (hl d)]; exact HL h0 h21 h k

/-- `hLenTo d`, from `k`, `lo` and `dbLen` in `r15`, `r17` and `r21`, puts `hLen` into `d`. -/
theorem hLenTo_ok {D : Nat} {s : State} : HLen hLenTo Sp (vP D) s D := by
  intro u d is Q hd0 hd21 h k
  exact wp_sub fun u₁ o₁ e₁ => wp_sub fun u₂ o₂ e₂ => wp_subi (hn := hd0) (h := by decide) fun u₃ o₃ e₃ =>
    k u₃ ((o₁.trans (o₂.trans o₃)).mono fun r hr => by
      simp only [List.mem_append, List.mem_singleton, or_self] at hr ⊢; exact hr) (by
      rw [e₃, e₂, e₁, o₁.get .r21 (fun hm => hd21 (List.mem_singleton.mp hm).symm), h.pk, h.plo, h.pdb, dbLen]
      exact hlen_eq _ _ D)

/-- An address from `hLen`, the working space and an offset, as the code adds them. -/
theorem off_hlen (S : Addr) (D o : Nat) : BitVec.ofNat 64 D + S + BitVec.ofNat 64 o = off S (o + D) := by
  simp only [off]; rw [BitVec.add_comm (BitVec.ofNat 64 D) S, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm]

end VG.Proof.RsaPss.PPC64LE
