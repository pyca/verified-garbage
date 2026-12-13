module

public import VerifiedGarbage.Proof.Framework.ICall
public import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Proof.Mgf1.Basic
public import VerifiedGarbage.Proof.RsaOaep.Mask
public import VerifiedGarbage.Proof.RsaOaep.PPC64LE.Calls
public import VerifiedGarbage.Proof.RsaOaep.PPC64LE.MgfArith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Mgf1.Bytes
import VerifiedGarbage.Proof.RsaOaep.PPC64LE.View
import VerifiedGarbage.Proof.RsaPkcs1Sig.Mem
import VerifiedGarbage.Proof.RsaPkcs1Sig.PPC64LE.Encode


/-!
# RSA paddings on PPC64LE: MGF1's blocks

Untrusted: everything here is checked by Lean. The blocks of MGF1's round
(`Impl.RsaOaep.PPC64LE.round`) between the calls: the counter written
big-endian to `S + oCtr` (`ctr_ok`, as `ctrV`) and the exclusive-or of
digest bytes into `dst` (`xorLoop_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.PPC64LE

open VG VG.PPC64LE VG.Impl.RsaOaep.PPC64LE VG.WriteBytes
open VG.Proof.RsaPkcs1Sig.PPC64LE (Only Keep MemTo wp_li wp_addi wp_subi wp_add wp_sub wp_and wp_xor wp_mov wp_lsr
  wp_stb wp_lbz wp_nil wp_countdown ofNat_succ')
open VG.Proof.RsaPkcs1Sig (bytesAt_length writeBytes_out)
open VG.Proof.Mgf1 (ifp ifn)

/-- Our part of the working space with `I2OSP(c, 4)` at `oCtr`. -/
def ctrV (V : Nat → Byte) (c : Nat) (o : Nat) : Byte :=
  if oCtr ≤ o ∧ o < oCtr + 4 then (Spec.Rsa.i2osp c 4).getD (o - oCtr) 0 else V o

section
variable {S : State → Addr} {vf : State → Reg → BitVec 64} {s : State} (P : Fits S s)
include P

omit P in
theorem off_add (S : Addr) (d j : Nat) : off S d + BitVec.ofNat 64 j = off S (d + j) := off_off S d j

omit P in
theorem view_w8' (m : Mem) {S : Addr} {d j o : Nat} (b : Byte) (hd : d + j < oRsa) (ho : o < oRsa) :
    view (m.writeW (off S d + BitVec.ofNat 64 j) b) S o = if o = d + j then b else view m S o := by
  rw [off_add]; exact view_w8 m b hd ho

/-- The counter, big-endian, to `S + oCtr`; then `update`'s arguments for it. -/
theorem ctr_ok {t : State} (h : Base S vf s t) {c : Nat} (h28 : t.gpr .r28 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    WP isa (.block updCtrArgs) t fun t' => Base S vf s t' ∧ (∀ r ∈ preserved, t'.gpr r = t.gpr r) ∧
      (∀ o < oRsa, view t'.mem (S s) o = ctrV (view t.mem (S s)) c o) ∧
      t'.gpr .r3 = off (S s) oSt ∧ t'.gpr .r4 = t.gpr .r25 ∧ t'.gpr .r5 = off (S s) oCtr ∧
      t'.gpr .r6 = BitVec.ofNat 64 4 ∧ t'.gpr .r7 = off (S s) oW := by
  obtain ⟨_, _, _, _, _, _⟩ := offs
  have hw : ∀ {u : State}, u.wr = t.wr → ∀ j < 4, InRegions u.wr (off (S s) oCtr + BitVec.ofNat 64 j) 1 :=
    fun hu j hj => by rw [hu, h.wr, off_add]; exact sc_inW P (by omega_arith)
  simp only [updCtrArgs]
  refine wp_addi fun u₁ o₁ e₁ => wp_mov fun u₂ o₂ e₂ => ?_
  have a₂ : u₂.gpr .r5 = off (S s) oCtr := by rw [o₂.get .r5, e₁, h.r14]
  have k₂ : Only [.r5, .r8] t u₂ := (o₁.trans o₂).mono
  refine wp_stb (a := off (S s) oCtr + BitVec.ofNat 64 3) (by rw [a₂]) (hw k₂.wr 3 (by omega_arith)) fun u₃ m₃ => ?_
  refine wp_lsr fun u₄ o₄ e₄ => ?_
  refine wp_stb (a := off (S s) oCtr + BitVec.ofNat 64 2) (by rw [o₄.get .r5, m₃.gpr, a₂])
    (hw (by rw [o₄.wr, m₃.wr, k₂.wr]) 2 (by omega_arith)) fun u₅ m₅ => ?_
  refine wp_lsr fun u₆ o₆ e₆ => ?_
  refine wp_stb (a := off (S s) oCtr + BitVec.ofNat 64 1) (by rw [o₆.get .r5, m₅.gpr, o₄.get .r5, m₃.gpr, a₂])
    (hw (by rw [o₆.wr, m₅.wr, o₄.wr, m₃.wr, k₂.wr]) 1 (by omega_arith)) fun u₇ m₇ => ?_
  refine wp_lsr fun u₈ o₈ e₈ => ?_
  refine wp_stb (a := off (S s) oCtr + BitVec.ofNat 64 0)
    (by rw [o₈.get .r5, m₇.gpr, o₆.get .r5, m₅.gpr, o₄.get .r5, m₃.gpr, a₂])
    (hw (by rw [o₈.wr, m₇.wr, o₆.wr, m₅.wr, o₄.wr, m₃.wr, k₂.wr]) 0 (by omega_arith)) fun u₉ m₉ => ?_
  refine wp_addi fun u₁₀ o₁₀ e₁₀ => wp_mov fun u₁₁ o₁₁ e₁₁ => wp_li (by decide) fun u₁₂ o₁₂ e₁₂ =>
    wp_addi fun u₁₃ o₁₃ e₁₃ => wp_nil ?_
  -- The bytes.
  have r8₂ : u₂.gpr .r8 = BitVec.ofNat 64 c := by rw [e₂, o₁.get .r28, h28]
  have r8₄ : u₄.gpr .r8 = BitVec.ofNat 64 (c / 2 ^ 8) := by rw [e₄, m₃.gpr, r8₂, shr8 (by omega_arith)]
  have r8₆ : u₆.gpr .r8 = BitVec.ofNat 64 (c / 2 ^ 8 / 2 ^ 8) := by
    rw [e₆, m₅.gpr, r8₄, shr8 (by omega_arith)]
  have r8₈ : u₈.gpr .r8 = BitVec.ofNat 64 (c / 2 ^ 8 / 2 ^ 8 / 2 ^ 8) := by
    rw [e₈, m₇.gpr, r8₆, shr8 (by omega_arith)]
  have k₁₃ : Only [.r3, .r4, .r6, .r7] u₉ u₁₃ := (o₁₀.trans (o₁₁.trans (o₁₂.trans o₁₃))).mono
  have hm : u₁₃.mem = (((t.mem.writeW (off (S s) oCtr + BitVec.ofNat 64 3) (BitVec.ofNat 8 c)).writeW
      (off (S s) oCtr + BitVec.ofNat 64 2) (BitVec.ofNat 8 (c / 2 ^ 8))).writeW (off (S s) oCtr + BitVec.ofNat 64 1)
      (BitVec.ofNat 8 (c / 2 ^ 8 / 2 ^ 8))).writeW (off (S s) oCtr + BitVec.ofNat 64 0)
      (BitVec.ofNat 8 (c / 2 ^ 8 / 2 ^ 8 / 2 ^ 8)) := by
    rw [k₁₃.mem, m₉.mem, r8₈, trunc8, o₈.mem, m₇.mem, r8₆, trunc8, o₆.mem, m₅.mem, r8₄, trunc8, o₄.mem, m₃.mem,
      r8₂, trunc8, k₂.mem]
  have hK : Keep [.r3, .r4, .r5, .r6, .r7, .r8] t u₁₃ :=
    (k₂.keep.trans (m₃.keep.trans (o₄.keep.trans (m₅.keep.trans (o₆.keep.trans (m₇.keep.trans
      (o₈.keep.trans (m₉.keep.trans k₁₃.keep)))))))).mono
  have hf : Frame [⟨off (S s) oCtr, 4⟩] t.mem u₁₃.mem := by
    rw [hm]
    have c : ∀ j < 4, Region.Contains ⟨off (S s) oCtr, 4⟩ (off (S s) oCtr + BitVec.ofNat 64 j) (8 / 8) :=
      fun j hj => Offset.contains_base _ (by omega_arith) (by omega_arith)
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 3 (by omega_arith))).writeW
      (List.mem_singleton_self _) _ (c 2 (by omega_arith)) |>.writeW (List.mem_singleton_self _) _ (c 1 (by omega_arith))).writeW
      (List.mem_singleton_self _) _ (c 0 (by omega_arith))
  refine ⟨h.keep P hK hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact .inl (sc_in (by omega_arith))),
    fun r hr => hK.gpr r (by revert r; decide), fun o ho => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm, view_w8' _ _ (by omega_arith) ho, view_w8' _ _ (by omega_arith) ho, view_w8' _ _ (by omega_arith) ho,
      view_w8' _ _ (by omega_arith) ho, ctrV, i2osp_four]
    rcases (show o = oCtr ∨ o = oCtr + 1 ∨ o = oCtr + 2 ∨ o = oCtr + 3 ∨ ¬(oCtr ≤ o ∧ o < oCtr + 4) by omega_arith) with
      h' | h' | h' | h' | h'
    · subst h'; simp
    · subst h'; simp
    · subst h'; simp
    · subst h'; simp
    · rw [ifn (by omega_arith), ifn (by omega_arith), ifn (by omega_arith), ifn (by omega_arith), ifn h']
  · rw [o₁₃.get .r3, o₁₂.get .r3, o₁₁.get .r3, e₁₀, m₉.gpr, o₈.get .r14, m₇.gpr, o₆.get .r14, m₅.gpr,
      o₄.get .r14, m₃.gpr, k₂.get .r14, h.r14]
  · rw [o₁₃.get .r4, o₁₂.get .r4, e₁₁, o₁₀.get .r25, m₉.gpr, o₈.get .r25, m₇.gpr, o₆.get .r25, m₅.gpr,
      o₄.get .r25, m₃.gpr, k₂.get .r25]
  · rw [k₁₃.get .r5, m₉.gpr, o₈.get .r5, m₇.gpr, o₆.get .r5, m₅.gpr, o₄.get .r5, m₃.gpr, a₂]
  · rw [o₁₃.get .r6, e₁₂]
  · rw [e₁₃, o₁₂.get .r14, o₁₁.get .r14, o₁₀.get .r14, m₉.gpr, o₈.get .r14, m₇.gpr, o₆.get .r14, m₅.gpr,
      o₄.get .r14, m₃.gpr, k₂.get .r14, h.r14]

end

/-- The `n` bytes at `p` XORed with those at `q`. -/
def xorAt (m : Mem) (p q : Addr) (n : Nat) : List Byte :=
  (List.range n).map fun i => m (p + BitVec.ofNat 64 i) ^^^ m (q + BitVec.ofNat 64 i)

theorem xorAt_length (m : Mem) (p q : Addr) (n : Nat) : (xorAt m p q n).length = n := by simp [xorAt]

theorem xorAt_take_succ (m : Mem) (p q : Addr) {n i : Nat} (hi : i < n) :
    (xorAt m p q n).take (i + 1) =
      (xorAt m p q n).take i ++ [m (p + BitVec.ofNat 64 i) ^^^ m (q + BitVec.ofNat 64 i)] := by
  simp only [xorAt]
  rw [← List.map_take, ← List.map_take, List.take_range, List.take_range, Nat.min_eq_left (by omega_arith),
    Nat.min_eq_left (by omega_arith), List.range_succ, List.map_append]
  rfl

/-- `xorBody`'s loop XORs the `n` bytes at `r11 = q` into those at
`r12 = p`, counted down in `r9`. -/
theorem xorLoop_ok {t : State} {p q : Addr} {n : Nat} (hn : 0 < n) (hn' : n < 2 ^ 64)
    (h11 : t.gpr .r11 = q) (h12 : t.gpr .r12 = p) (h9 : t.gpr .r9 = BitVec.ofNat 64 n)
    (hr : ∀ j < n, InRegions (t.rd ++ t.wr) (q + BitVec.ofNat 64 j) 1)
    (hw : ∀ i < n, InRegions t.wr (p + BitVec.ofNat 64 i) 1)
    (hd : ∀ j < n, ∀ i < n, q + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 i)
    (hp : ∀ i < n, ∀ j < n, i ≠ j → p + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    WP isa (.loop (.block xorBody) (.nonzero .d .r9)) t fun t' => Keep [.r8, .r9, .r10, .r11, .r12] t t' ∧
      t'.mem = writeBytes t.mem p (xorAt t.mem p q n) := by
  refine WP.mono (wp_countdown (cnt := .r9) hn' hn
    (fun i u => Keep [.r8, .r9, .r10, .r11, .r12] t u ∧
      u.mem = writeBytes t.mem p ((xorAt t.mem p q n).take i) ∧
      u.gpr .r12 = p + BitVec.ofNat 64 i ∧ u.gpr .r11 = q + BitVec.ofNat 64 i) ?_
    ⟨Keep.refl _ _, by simp [writeBytes_nil], by simp [h12], by simp [h11]⟩ h9) fun u h => ⟨h.1, ?_⟩
  · intro i hi u ⟨hK, hm, h12', h11'⟩ _
    have hR : InRegions (u.rd ++ u.wr) (u.gpr .r11 + BitVec.ofNat 64 0) 1 := by
      rw [h11', hK.rd, hK.wr, BitVec.add_zero]; exact hr _ hi
    have hvq : u.mem (q + BitVec.ofNat 64 i) = t.mem (q + BitVec.ofNat 64 i) := by
      rw [hm, writeBytes_out _ _ _ _ n (fun i' hi' => hd i hi i' hi')
        (by simp only [List.length_take, xorAt_length]; omega_arith)]
    have hvp : u.mem (p + BitVec.ofNat 64 i) = t.mem (p + BitVec.ofNat 64 i) := by
      rw [hm, writeBytes_out _ _ _ _ i (fun i' hi' => hp i hi i' (by omega_arith) (by omega_arith))
        (by simp only [List.length_take, xorAt_length]; omega_arith)]
    refine wp_lbz rfl hR fun u₁ o₁ e₁ => ?_
    have hR' : InRegions (u₁.rd ++ u₁.wr) (u₁.gpr .r12 + BitVec.ofNat 64 0) 1 := by
      rw [o₁.get .r12, h12', o₁.rd, o₁.wr, hK.rd, hK.wr, BitVec.add_zero]
      obtain ⟨r, hr', hc⟩ := hw i hi
      exact ⟨r, List.mem_append_right _ hr', hc⟩
    refine wp_lbz rfl hR' fun u₂ o₂ e₂ => wp_xor fun u₃ o₃ e₃ => ?_
    have hA : InRegions u₃.wr (u₃.gpr .r12 + BitVec.ofNat 64 0) 1 := by
      rw [o₃.wr, o₂.wr, o₁.wr, o₃.get .r12, o₂.get .r12, o₁.get .r12, h12', hK.wr, BitVec.add_zero]; exact hw _ hi
    refine wp_stb rfl hA fun u₄ m₄ => wp_addi fun u₅ o₅ e₅ => wp_addi fun u₆ o₆ e₆ =>
      wp_subi fun u₇ o₇ e₇ => wp_nil ?_
    have hK' : Keep [.r8, .r9, .r10, .r11, .r12] u u₇ :=
      (o₁.keep.trans (o₂.keep.trans (o₃.keep.trans (m₄.keep.trans (o₅.keep.trans (o₆.keep.trans
        o₇.keep)))))).mono
    have hlt : ((xorAt t.mem p q n).take i).length = i := by simp [xorAt_length]; omega_arith
    refine ⟨⟨(hK.trans hK').mono, ?_, ?_, ?_⟩, ?_⟩
    · rw [o₇.mem, o₆.mem, o₅.mem, m₄.mem, e₃, e₂, o₂.get .r10, e₁, o₃.mem, o₂.mem, o₁.mem, o₂.get .r12 |> fun _ =>
        o₃.get .r12]
      rw [o₂.get .r12, o₁.get .r12, h12', h11']
      simp only [BitVec.add_zero]
      rw [hvp, hvq, byte_xor, hm, xorAt_take_succ _ _ _ hi, writeBytes_snoc _ _ _ _ (by omega_arith), hlt]
    · rw [o₇.get .r12, e₆, o₅.get .r12, m₄.gpr, o₃.get .r12, o₂.get .r12, o₁.get .r12, h12', ofNat_succ']
    · rw [o₇.get .r11, o₆.get .r11, e₅, m₄.gpr, o₃.get .r11, o₂.get .r11, o₁.get .r11, h11', ofNat_succ']
    · rw [e₇, o₆.get .r9, o₅.get .r9, m₄.gpr, o₃.get .r9, o₂.get .r9, o₁.get .r9]
  · rw [List.take_of_length_le (by simp [xorAt_length])] at h
    exact h.2.1

end VG.Proof.RsaOaep.PPC64LE

end

/-!
# RSAES-OAEP on PPC64LE: MGF1's blocks, with the hash function of a table

Untrusted: everything here is checked by Lean. The blocks of MGF1's round
(`Impl.RsaOaep.PPC64LE.roundT`) between the calls: the counter written
big-endian to `S + oCtr` (`ctr_ok`, as `ctrV`), the selection of how many
digest bytes go into `dst` (`xorHeadT_ok`), their exclusive-or into it
(`xorLoop_ok`), and the next counter (`nextCtrT_ok`). MGF1's hash function
is that of the table that is our stack argument `j` (`TabS`: what the table
holds on entry, where nothing we write reaches it), whose words a load
through the stack argument reads (`wp_tword`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.PPC64LE

open VG VG.PPC64LE VG.Impl.RsaOaep.PPC64LE VG.WriteBytes
open VG.Proof.RsaPkcs1Sig.PPC64LE (Only Keep MemTo wp_li wp_addi wp_subi wp_add wp_sub wp_and wp_xor wp_mov wp_lsr
  wp_stb wp_lbz wp_nil wp_countdown ofNat_succ' wp_addSp wp_ld)
open VG.Impl.Hmac.Stream.PPC64LE (Hash)

/-! ## The table -/

/-- At `p` in `m`, the addresses `sy` gives `G`'s `init`, `update` and
`finalize`. -/
def TabMem (G : Hash) (sy : String → Addr) (p : Addr) (m : Mem) : Prop :=
  m.readW p 64 = sy G.initN ∧ m.readW (p + BitVec.ofNat 64 8) 64 = sy G.updN ∧
    m.readW (p + BitVec.ofNat 64 16) 64 = sy G.finN

/-- An indirect call of `f`'s functions, at the addresses `sy` gives, to the
address of one of `G`'s functions reaches it. -/
structure TabOK (G : Hash) (f : Fns) (sy : String → Addr) : Prop where
  i : f.init.find? (fun q => sy q.1 == sy G.initN) = some (G.initN, G.initC)
  u : f.upd.find? (fun q => sy q.1 == sy G.updN) = some (G.updN, G.updC)
  f : f.fin.find? (fun q => sy q.1 == sy G.finN) = some (G.finN, G.finC)

/-- The table of `G` at `p` that is our stack argument `j`, as on entry `s`:
the argument and the table readable, and apart from what we write (`kR s`,
our part of the working space); the table holding `G`'s functions'
addresses (an indirect call reaching them) and its digest length. -/
structure TabS (G : Hash) (f : Fns) (j : Nat) (S : State → Addr) (s : State) (p : Addr) : Prop where
  jo : arg j < 2 ^ 15 ∧ arg j % 4 = 0
  arg : s.mem.readW (stackArgAddr s j) 64 = p
  argR : InRegions s.rd (stackArgAddr s j) 8
  argK : Region.Disjoint ⟨stackArgAddr s j, 8⟩ (kR s)
  argS : Region.Disjoint ⟨stackArgAddr s j, 8⟩ (SC S s)
  tR : ∀ k < 7, InRegions s.rd (p + BitVec.ofNat 64 (8 * k)) 8
  tK : ∀ k < 7, Region.Disjoint ⟨p + BitVec.ofNat 64 (8 * k), 8⟩ (kR s)
  tS : ∀ k < 7, Region.Disjoint ⟨p + BitVec.ofNat 64 (8 * k), 8⟩ (SC S s)
  mem : TabMem G s.syms p s.mem
  d : s.mem.readW (p + BitVec.ofNat 64 48) 64 = BitVec.ofNat 64 G.D
  ok : TabOK G f s.syms

/-- `TabS` of a state with `s`'s stack pointer, regions, statics' addresses
and working space, and memory as `s`'s apart from regions disjoint from the
stack argument and the table. -/
theorem TabS.transfer {G : Hash} {f : Fns} {j : Nat} {S S' : State → Addr} {s s' : State} {p : Addr}
    (T : TabS G f j S s p) (hsp : s'.sp = s.sp) (hrd : s'.rd = s.rd) (hsy : s'.syms = s.syms)
    (hS : SC S' s' = SC S s) {rs : List Region} (hm : Frame rs s.mem s'.mem)
    (ha : ∀ r ∈ rs, Region.Disjoint ⟨stackArgAddr s j, 8⟩ r)
    (ht : ∀ k < 7, ∀ r ∈ rs, Region.Disjoint ⟨p + BitVec.ofNat 64 (8 * k), 8⟩ r) : TabS G f j S' s' p := by
  have eA : stackArgAddr s' j = stackArgAddr s j := by simp only [stackArgAddr, hsp]
  have eK : kR s' = kR s := by simp only [kR, hsp]
  have rd : ∀ k < 7, s'.mem.readW (p + BitVec.ofNat 64 (8 * k)) 64 = s.mem.readW (p + BitVec.ofNat 64 (8 * k)) 64 :=
    fun k hk => hm.readW (w := 64) (Region.contains_self _ _) (ht k hk) (by decide)
  obtain ⟨m0, m1, m2⟩ := T.mem
  have r0 := rd 0 (by decide)
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at r0
  refine ⟨T.jo, ?_, by rw [hrd, eA]; exact T.argR, by rw [eA, eK]; exact T.argK, by rw [eA, hS]; exact T.argS,
    fun k hk => by rw [hrd]; exact T.tR k hk, fun k hk => by rw [eK]; exact T.tK k hk,
    fun k hk => by rw [hS]; exact T.tS k hk, ⟨?_, ?_, ?_⟩, ?_, by rw [hsy]; exact T.ok⟩
  · rw [eA, hm.readW (w := 64) (Region.contains_self _ _) ha (by decide)]; exact T.arg
  · rw [hsy, r0]; exact m0
  · rw [hsy, rd 1 (by decide)]; exact m1
  · rw [hsy, rd 2 (by decide)]; exact m2
  · rw [rd 6 (by decide)]; exact T.d

/-- A word of memory apart from what `Base` lets us write is as on entry. -/
theorem Base.readW_apart {S : State → Addr} {vf : State → Reg → BitVec 64} {s t : State} (h : Base S vf s t)
    {a : Addr} (hk : Region.Disjoint ⟨a, 8⟩ (kR s)) (hs : Region.Disjoint ⟨a, 8⟩ (SC S s)) :
    t.mem.readW a 64 = s.mem.readW a 64 :=
  (h.mem.readW (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hk
    · exact hs) (by decide))

/-- The table's word `k` into `d`, through our stack argument `j`. -/
theorem wp_tword {G : Hash} {f : Fns} {j : Nat} {S : State → Addr} {vf : State → Reg → BitVec 64} {s t : State}
    {p : Addr} (T : TabS G f j S s p) (h : Base S vf s t) {k : Nat} (hk : k < 7) {d : Reg} (hd : d ≠ .r0)
    {is : List Instr} {Q : State → Prop}
    (kk : ∀ t', Only [d] t t' → t'.gpr d = s.mem.readW (p + BitVec.ofNat 64 (8 * k)) 64 → WP isa (.block is) t' Q) :
    WP isa (.block (tword d j k ++ is)) t Q := by
  simp only [tword, List.cons_append, List.nil_append]
  refine wp_addSp fun u₁ o₁ e₁ => wp_ld (a := stackArgAddr s j) (by rw [e₁, h.sp, BitVec.add_zero, stackArgAddr_fb])
    (by rw [o₁.rd, h.rd]; exact let ⟨R, hR, hc⟩ := T.argR; ⟨R, List.mem_append_left _ hR, hc⟩)
    (fun u₂ o₂ e₂ => wp_ld (a := p + BitVec.ofNat 64 (8 * k)) (by rw [e₂, o₁.mem, h.readW_apart T.argK T.argS, T.arg])
      (by rw [o₂.rd, o₁.rd, h.rd]; exact let ⟨R, hR, hc⟩ := T.tR k hk; ⟨R, List.mem_append_left _ hR, hc⟩)
      (fun u₃ o₃ e₃ => kk u₃ ((o₁.trans (o₂.trans o₃)).mono fun r hr => by
        simp only [List.mem_append, List.mem_singleton, or_self] at hr ⊢; exact hr) (by
        rw [e₃, o₂.mem, o₁.mem, h.readW_apart (T.tK k hk) (T.tS k hk)])) hd (by omega_using [hk])) hd T.jo

open VG.Proof.RsaPkcs1Sig (bytesAt_length writeBytes_out)
open VG.Proof.Mgf1 (ifp ifn)

section
variable {S : State → Addr} {vf : State → Reg → BitVec 64} {s : State} (P : Fits S s)
include P

end

/-- How many bytes of the digest go into `dst`: `min(hLen, dstLen - done)`,
`hLen` the table's word 6. -/
theorem xorHeadT_ok {G : Hash} {f : Fns} {j : Nat} {S' : State → Addr} {vf : State → Reg → BitVec 64} {s₀ : State}
    {p : Addr} (T : TabS G f j S' s₀ p) {t : State} (hb : Base S' vf s₀ t) {S : Addr}
    {dst dstLen done : Nat}
    (hD : G.D < 2 ^ 15) (h14 : t.gpr .r14 = S) (h26 : t.gpr .r26 = off S dst) (h27 : t.gpr .r27 = BitVec.ofNat 64 dstLen)
    (h29 : t.gpr .r29 = BitVec.ofNat 64 done) (hlt : done < dstLen) (hdl : dstLen < 2 ^ 63) :
    WP isa (.block (xorHeadT j)) t fun t' => Only [.r6, .r7, .r8, .r9, .r10, .r11, .r12] t t' ∧
      t'.gpr .r11 = off S oDig ∧ t'.gpr .r12 = off S (dst + done) ∧
      t'.gpr .r9 = BitVec.ofNat 64 (min G.D (dstLen - done)) := by
  simp only [xorHeadT]
  refine wp_tword T hb (k := 6) (by decide) (by decide) fun u₀ o₀ e₀ => ?_
  rw [show 8 * 6 = 48 from rfl, T.d] at e₀
  refine wp_addi fun u₁ o₁ e₁ => wp_add fun u₂ o₂ e₂ => wp_sub fun u₃ o₃ e₃ => ?_
  refine wp_sub fun u₅ o₅ e₅ => wp_lsr fun u₆ o₆ e₆ => wp_li (by decide) fun u₇ o₇ e₇ => wp_sub fun u₈ o₈ e₈ =>
    wp_and fun u₉ o₉ e₉ => wp_add fun u₁₀ o₁₀ e₁₀ => wp_nil ?_
  have k : Only [.r6, .r7, .r8, .r9, .r10, .r11, .r12] t u₁₀ :=
    (o₀.trans (o₁.trans (o₂.trans (o₃.trans (o₅.trans (o₆.trans (o₇.trans (o₈.trans (o₉.trans o₁₀))))))))).mono
  have r8 : u₃.gpr .r8 = BitVec.ofNat 64 (dstLen - done) := by
    rw [e₃, o₂.get .r27, o₂.get .r29, o₁.get .r27, o₁.get .r29, o₀.get .r27, o₀.get .r29, h27, h29,
      Offset.ofNat_sub_ofNat (by omega_arith)]
  have r9 : u₃.gpr .r9 = BitVec.ofNat 64 G.D := by rw [o₃.get .r9, o₂.get .r9, o₁.get .r9, e₀]
  have r10 : u₅.gpr .r10 = BitVec.ofNat 64 (dstLen - done) - BitVec.ofNat 64 G.D := by
    rw [e₅, r8, r9]
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [o₁₀.get .r11, o₉.get .r11, o₈.get .r11, o₇.get .r11, o₆.get .r11, o₅.get .r11, o₃.get .r11,
      o₂.get .r11, e₁, o₀.get .r14, h14]
  · rw [o₁₀.get .r12, o₉.get .r12, o₈.get .r12, o₇.get .r12, o₆.get .r12, o₅.get .r12, o₃.get .r12, e₂,
      o₁.get .r26, o₁.get .r29, o₀.get .r26, o₀.get .r29, h26, h29, off_add]
  · rw [e₁₀, o₉.get .r9, o₈.get .r9, o₇.get .r9, o₆.get .r9, o₅.get .r9, r9, e₉, o₈.get .r10, o₇.get .r10,
      o₆.get .r10, r10, e₈, e₇, o₇.get .r6, e₆, r10]
    exact minSel (by omega_arith) (by omega_arith)

/-- `nextCtrT`: the next counter and `done`, and in `r12` whether `done` is
still below `dstLen`. -/
theorem nextCtrT_ok {G : Hash} {f : Fns} {j : Nat} {S' : State → Addr} {vf : State → Reg → BitVec 64} {s₀ : State}
    {p : Addr} (T : TabS G f j S' s₀ p) {t : State} (hb : Base S' vf s₀ t) {c done dstLen : Nat}
    (h28 : t.gpr .r28 = BitVec.ofNat 64 c) (h29 : t.gpr .r29 = BitVec.ofNat 64 done)
    (h27 : t.gpr .r27 = BitVec.ofNat 64 dstLen) (hd : done + G.D < 2 ^ 63) (hdl : dstLen < 2 ^ 63) :
    WP isa (.block (nextCtrT j)) t fun t' => Only [.r28, .r29, .r12] t t' ∧
      t'.gpr .r28 = BitVec.ofNat 64 (c + 1) ∧ t'.gpr .r29 = BitVec.ofNat 64 (done + G.D) ∧
      (t'.gpr .r12 != 0) = decide (done + G.D < dstLen) := by
  simp only [nextCtrT]
  refine wp_tword T hb (k := 6) (by decide) (by decide) fun u₀ o₀ e₀ => ?_
  rw [show 8 * 6 = 48 from rfl, T.d] at e₀
  refine wp_addi fun u₁ o₁ e₁ => wp_add fun u₂ o₂ e₂ => wp_sub fun u₃ o₃ e₃ => wp_lsr fun u₄ o₄ e₄ =>
    wp_nil ⟨(o₀.trans (o₁.trans (o₂.trans (o₃.trans o₄)))).mono, ?_, ?_, ?_⟩
  · rw [o₄.get .r28, o₃.get .r28, o₂.get .r28, e₁, o₀.get .r28, h28, BitVec.ofNat_add]
  · rw [o₄.get .r29, o₃.get .r29, e₂, o₁.get .r29, o₁.get .r12, o₀.get .r29, h29, e₀, BitVec.ofNat_add]
  · rw [e₄, e₃, o₂.get .r27, e₂, o₁.get .r29, o₁.get .r27, o₁.get .r12, o₀.get .r29, o₀.get .r27, h29, h27, e₀,
      ← BitVec.ofNat_add]
    exact ne_zero_ltBit hd hdl

end VG.Proof.RsaOaep.PPC64LE

end

/-! ### `RsaOaep.PPC64LE.Mgf`, which this module and modules that import it used -/

section

/-!
# RSA paddings on PPC64LE: MGF1

Untrusted: everything here is checked by Lean. Where `src` and `dst` lie
(`MFit`), the bytes of an exclusive-or (`xorAt_getD`) and those of `src`
from the view (`bytesAt_view`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.PPC64LE

open VG VG.PPC64LE VG.Impl.RsaOaep.PPC64LE VG.WriteBytes
open VG.Impl.Hmac.Stream.PPC64LE (Hash)
open VG.Proof.Hmac.Stream.PPC64LE (HashOK)
open VG.Proof.RsaPkcs1Sig.PPC64LE (Only Keep MemTo wp_li wp_addi wp_mov wp_nil eval_nonzero)
open VG.Proof.RsaPkcs1Sig (bytesAt_length)
open VG.Proof.RsaOaep (mixV srcB)
open VG.Proof.Mgf1 (ifp ifn)

/-- `src`, `srcLen`, `dst` and `dstLen`: in `EM`'s place, and apart. -/
structure MFit (src srcLen dst dstLen : Nat) : Prop where
  fs : src + srcLen ≤ 1024
  fd : dst + dstLen ≤ 1024
  sep : src + srcLen ≤ dst ∨ dst + dstLen ≤ src
  pos : 0 < dstLen

theorem xorAt_getD (m : Mem) (p q : Addr) {n i : Nat} (hi : i < n) :
    (xorAt m p q n).getD i 0 = m (p + BitVec.ofNat 64 i) ^^^ m (q + BitVec.ofNat 64 i) := by
  simp [xorAt, List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-- The bytes of `src`, from the view. -/
theorem bytesAt_view (m : Mem) (S : Addr) (src n : Nat) :
    Spec.Rsa.bytesAt m (off S src) n = srcB (view m S) src n := by
  simp only [Spec.Rsa.bytesAt, srcB, view]
  exact List.map_congr_left fun i _ => by rw [off_add]

end VG.Proof.RsaOaep.PPC64LE

end

end

/-!
# RSAES-OAEP on PPC64LE: MGF1 with the hash function of a table

Untrusted: everything here is checked by Lean. `roundT_ok`: a round of
`mgfXorT` XORs the next block of the mask into `dst` (`MgfIT`, the invariant:
after `c` rounds, the first `min(c hLen, dstLen)` bytes of the mask are
XORed in); `mgfXorT_ok`: `dst ⊕= MGF1(src, dstLen)` in `EM`'s place (`mixV`).
As on AArch64 (`Proof/RsaOaep/AArch64/MgfT.lean`), with the hash function
`G` of the table that is our stack argument `j` (`TabS`): each call through
it (`tcallT_ok`) runs as `G`'s (`initT_ok`, `updT_ok`, `finT_ok`), the
addresses of the statics being those of the entry.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.PPC64LE

open VG VG.PPC64LE VG.Impl.RsaOaep.PPC64LE VG.WriteBytes
open VG.Impl.Hmac.Stream.PPC64LE (Hash)
open VG.Proof.Hmac.Stream.PPC64LE (HashOK)
open VG.Proof.RsaPkcs1Sig.PPC64LE (Only Keep MemTo wp_li wp_addi wp_mov wp_nil eval_nonzero)
open VG.Impl.RsaOaep.PPC64LE (Fns tcall tword)
open VG.Proof.RsaPkcs1Sig (bytesAt_length)
open VG.Proof.RsaOaep (mixV srcB)
open VG.Proof.Mgf1 (ifp ifn)

/-- After `c` rounds: `Base`, MGF1's registers, and the first
`min(c D, dstLen)` bytes of the mask `mk` XORed into `dst` in `EM`'s place,
whose view was `V`. -/
structure MgfIT (S : State → Addr) (vf : State → Reg → BitVec 64) (s : State) (V : Nat → Byte) (mk : List Byte) (src srcLen dst dstLen D c : Nat) (v : State) :
    Prop where
  base : Base S vf s v
  r24 : v.gpr .r24 = off (S s) src
  r25 : v.gpr .r25 = BitVec.ofNat 64 srcLen
  r26 : v.gpr .r26 = off (S s) dst
  r27 : v.gpr .r27 = BitVec.ofNat 64 dstLen
  r28 : v.gpr .r28 = BitVec.ofNat 64 c
  r29 : v.gpr .r29 = BitVec.ofNat 64 (c * D)
  em : ∀ o < oSt, view v.mem (S s) o = mixV V mk dst (min (c * D) dstLen) o
  sy : v.syms = s.syms

section
variable {S : State → Addr} {vf : State → Reg → BitVec 64} {s : State} (P : Fits S s)
include P

/-! ## A call through the table -/

omit P in
theorem not_r12 {r : Reg} (hr : r ∈ preserved) : r ∉ [.r12] := fun h' => by
  rw [List.mem_singleton] at h'; subst h'; exact absurd hr (by decide)

section TCall
variable {G : Hash} {f : Fns} {j : Nat} {p : Addr} (T : TabS G f j S s p)
include T

omit P in
/-- The call of the table's function `k`, among `ts`, which reaches `n`, as
the call of `n` from the state the load of its address leaves. -/
theorem tcallT_ok {t : State} (h : Base S vf s t) (sy : t.syms = s.syms) {k : Nat} (hk : k < 3)
    {ts : List (String × Prog isa)} {n : String} {c : Prog isa}
    (hf : ts.find? (fun q => s.syms q.1 == s.syms n) = some (n, c))
    (hw : s.mem.readW (p + BitVec.ofNat 64 (8 * k)) 64 = s.syms n) {Q : State → Prop}
    (kk : ∀ t', Only [.r12] t t' → t'.syms = t.syms → WP isa (.call n c) t' Q) : WP isa (tcall j k ts) t Q := by
  show WP isa (.seq (.block (tword .r12 j k ++ [])) (Code.icalls .bctrl ts)) t Q
  refine WP.seq (WP.of_syms (wp_tword T h (by omega_using [hk]) (by decide) fun t' o e => wp_nil fun sy' => ?_))
  refine WP.icalls_of_call (a := t'.gpr .r12) rfl ?_ (kk t' o sy')
  show ts.find? (fun q => t'.syms q.1 == t'.gpr .r12) = _
  rw [e, hw, sy', sy]; exact hf

/-- `init` through the table. -/
theorem initT_ok (hG : HashOK G) {t : State} (h : Base S vf s t) (sy : t.syms = s.syms)
    (h3 : t.gpr .r3 = off (S s) oSt) :
    WP isa (tcall j 0 f.init) t fun t' => (Base S vf s t' ∧ (∀ r ∈ preserved, t'.gpr r = t.gpr r) ∧
      Same (S s) t t' [(oSt, G.S)] ∧ hG.SH.Repr t'.mem (off (S s) oSt) []) ∧ t'.syms = s.syms :=
  tcallT_ok T h sy (k := 0) (by decide) T.ok.i (by rw [Nat.mul_zero, BitVec.add_zero]; exact T.mem.1)
    fun t' o sy' => WP.mono_syms (init_ok P hG (h.only P o) (by rw [o.get .r3]; exact h3))
      fun t'' ⟨b, g, sm, r⟩ sy'' => ⟨⟨b, fun q hq => (g q hq).trans (o.gpr q (not_r12 hq)),
        (Same.of_mem o.mem _).trans sm, r⟩, sy''.trans (sy'.trans sy)⟩

/-- `update` through the table. -/
theorem updT_ok (hG : HashOK G) {t : State} (h : Base S vf s t) (sy : t.syms = s.syms) {dat : Addr} {len : Nat}
    (h3 : t.gpr .r3 = off (S s) oSt) (h5 : t.gpr .r5 = dat) (h6 : (t.gpr .r6).toNat = len)
    (h7 : t.gpr .r7 = off (S s) oW) (hdc : Covers [⟨dat, len⟩] (t.rd ++ t.wr))
    (hd₁ : Region.Disjoint ⟨dat, len⟩ ⟨off (S s) oSt, G.S⟩) (hd₂ : Region.Disjoint ⟨dat, len⟩ ⟨off (S s) oW, G.W⟩)
    (hd₃ : (cR s).Disjoint ⟨dat, len⟩) :
    WP isa (tcall j 1 f.upd) t fun t' => (Base S vf s t' ∧ (∀ r ∈ preserved, t'.gpr r = t.gpr r) ∧
      Same (S s) t t' [(oSt, G.S), (oW, G.W)] ∧
      ∀ m, hG.SH.Repr t.mem (off (S s) oSt) m → t.gpr .r4 = BitVec.ofNat 64 m.length →
        hG.SH.Repr t'.mem (off (S s) oSt) (m ++ Spec.Sha256.bytesAt t.mem dat len)) ∧ t'.syms = s.syms :=
  tcallT_ok T h sy (k := 1) (by decide) T.ok.u (by rw [Nat.mul_one]; exact T.mem.2.1)
    fun t' o sy' => WP.mono_syms (upd_ok P hG (h.only P o) (by rw [o.get .r3]; exact h3) (by rw [o.get .r5]; exact h5)
      (by rw [o.get .r6]; exact h6) (by rw [o.get .r7]; exact h7) (by rw [o.rd, o.wr]; exact hdc) hd₁ hd₂ hd₃)
      fun t'' ⟨b, g, sm, r⟩ sy'' => ⟨⟨b, fun q hq => (g q hq).trans (o.gpr q (not_r12 hq)),
        (Same.of_mem o.mem _).trans sm, fun m hm h4 => by
          have := r m (by rw [o.mem]; exact hm) (by rw [o.get .r4]; exact h4)
          rwa [o.mem] at this⟩, sy''.trans (sy'.trans sy)⟩

/-- `finalize` through the table. -/
theorem finT_ok (hG : HashOK G) {t : State} (h : Base S vf s t) (sy : t.syms = s.syms)
    (h3 : t.gpr .r3 = off (S s) oSt) (h5 : t.gpr .r5 = off (S s) oDig) (h6 : t.gpr .r6 = off (S s) oW) :
    WP isa (tcall j 2 f.fin) t fun t' => (Base S vf s t' ∧ (∀ r ∈ preserved, t'.gpr r = t.gpr r) ∧
      Same (S s) t t' [(oSt, G.S), (oDig, G.FD), (oW, G.W)] ∧
      ∀ m, hG.SH.Repr t.mem (off (S s) oSt) m → m.length < 2 ^ 64 → t.gpr .r4 = BitVec.ofNat 64 m.length →
        Spec.Sha256.bytesAt t'.mem (off (S s) oDig) G.FD = hG.fh m) ∧ t'.syms = s.syms :=
  tcallT_ok T h sy (k := 2) (by decide) T.ok.f (by rw [show 8 * 2 = 16 from rfl]; exact T.mem.2.2)
    fun t' o sy' => WP.mono_syms (fin_ok P hG (h.only P o) (by rw [o.get .r3]; exact h3) (by rw [o.get .r5]; exact h5)
      (by rw [o.get .r6]; exact h6))
      fun t'' ⟨b, g, sm, r⟩ sy'' => ⟨⟨b, fun q hq => (g q hq).trans (o.gpr q (not_r12 hq)),
        (Same.of_mem o.mem _).trans sm, fun m hm hl h4 =>
          r m (by rw [o.mem]; exact hm) hl (by rw [o.get .r4]; exact h4)⟩, sy''.trans (sy'.trans sy)⟩

end TCall

theorem roundT_ok {G : Hash} (hG : HashOK G) {f : Fns} {j : Nat} {p : Addr} (T : TabS G f j S s p)
    {Gs : Spec.Mgf1.Hash} (hGh : ∀ x, Gs.hash x = hG.SH.H.hash x)
    (hGl : Gs.len = G.D) (hGv : Proof.Mgf1.Valid Gs) {V : Nat → Byte} {src srcLen dst dstLen c : Nat}
    (hf : MFit src srcLen dst dstLen) {v : State}
    (I : MgfIT S vf s V (Spec.Mgf1.mgf1 Gs (srcB V src srcLen) dstLen) src srcLen dst dstLen G.D c v)
    (hc : c * G.D < dstLen) :
    WP isa (roundT f j) v fun v' => (v'.gpr .r12 != 0) = decide ((c + 1) * G.D < dstLen) ∧
      MgfIT S vf s V (Spec.Mgf1.mgf1 Gs (srcB V src srcLen) dstLen) src srcLen dst dstLen G.D (c + 1) v' := by
  obtain F := hfits hG
  obtain ⟨_, hSt, hDg, hCt, hW, hRs⟩ := offs
  have hD0 := hG.hD0
  have hD64 := hG.hD64
  have hDF := hG.hDF
  have hfs := hf.fs
  have hfd := hf.fd
  have hsep := hf.sep
  obtain hcD : c ≤ c * G.D := Nat.le_mul_of_pos_right c hD0
  -- The registers MGF1 keeps.
  let mg : List Reg := [.r24, .r25, .r26, .r27, .r28, .r29]
  obtain pm : ∀ r ∈ mg, r ∈ preserved := by decide
  refine WP.of_syms ?_
  -- `init`.
  refine WP.seq (WP.of_syms (wp_addi fun t₁ o₁ e₁ => wp_nil fun sy₁ => ?_))
  obtain b₁ := I.base.only P o₁
  refine WP.seq (WP.mono (initT_ok P T hG b₁ (sy₁.trans I.sy) (by rw [e₁, I.base.r14]))
    fun t₂ ⟨⟨b₂, g₂, s₂, r₂⟩, sy₂⟩ => ?_)
  obtain m₂ : ∀ r ∈ mg, t₂.gpr r = v.gpr r := fun r hr => by
    rw [g₂ r (pm r hr), o₁.gpr r (by revert r; decide)]
  -- `update` with `src`.
  refine WP.seq (WP.of_syms (wp_addi fun t₃ o₃ e₃ => wp_li (by decide) fun t₄ o₄ e₄ => wp_mov fun t₅ o₅ e₅ =>
    wp_mov fun t₆ o₆ e₆ => wp_addi fun t₇ o₇ e₇ => wp_nil fun sy₇ => ?_))
  obtain k₇ : Only [.r3, .r4, .r5, .r6, .r7] t₂ t₇ := (o₃.trans (o₄.trans (o₅.trans (o₆.trans o₇)))).mono
  obtain b₇ := b₂.only P k₇
  refine WP.seq (WP.mono (updT_ok P T hG b₇ (sy₇.trans sy₂) (dat := off (S s) src) (len := srcLen)
    (by rw [o₇.get .r3, o₆.get .r3, o₅.get .r3, o₄.get .r3, e₃, b₂.r14])
    (by rw [o₇.get .r5, o₆.get .r5, e₅, o₄.get .r24, o₃.get .r24, m₂ _ (by decide), I.r24])
    (by rw [o₇.get .r6, e₆, o₅.get .r25, o₄.get .r25, o₃.get .r25, m₂ _ (by decide), I.r25, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_arith)])
    (by rw [e₇, o₆.get .r14, o₅.get .r14, o₄.get .r14, o₃.get .r14, b₂.r14])
    (Covers.right (by rw [b₇.wr]; exact sc_cov P (by omega_arith))) (sdis (.inl (by omega_arith)) (by omega_arith) (by omega_arith))
    (sdis (.inl (by omega_arith)) (by omega_arith) (by omega_arith)) (cR_dis P (by omega_arith)))
    fun t₈ ⟨⟨b₈, g₈, s₈, r₈⟩, sy₈⟩ => ?_)
  obtain m₈ : ∀ r ∈ mg, t₈.gpr r = v.gpr r := fun r hr => by
    rw [g₈ r (pm r hr), k₇.gpr r (by revert r; decide), m₂ r hr]
  obtain hsrc : Spec.Rsa.bytesAt t₇.mem (off (S s) src) srcLen = srcB V src srcLen := by
    rw [bytesAt_view]
    refine List.map_congr_left fun i hi => ?_
    obtain hi := List.mem_range.mp hi
    rw [k₇.mem, s₂ _ (by omega_arith) (by simp; omega_arith), o₁.mem, I.em _ (by omega_arith), mixV, ifn (by omega_arith)]
  obtain hR8 : hG.SH.Repr t₈.mem (off (S s) oSt) (srcB V src srcLen) := by
    have := r₈ [] (by rw [k₇.mem]; exact r₂) (by rw [o₇.get .r4, o₆.get .r4, o₅.get .r4, e₄]; rfl)
    rw [List.nil_append] at this
    exact hsrc ▸ this
  -- The counter, and `update` with it.
  refine WP.seq (WP.mono_syms (ctr_ok P b₈ (c := c) (by rw [m₈ _ (by decide), I.r28]) (by omega_arith))
    fun t₉ ⟨b₉, g₉, v₉, x3, x4, x5, x6, x7⟩ sy₉ => ?_)
  obtain m₉ : ∀ r ∈ mg, t₉.gpr r = v.gpr r := fun r hr => by rw [g₉ r (pm r hr), m₈ r hr]
  obtain hR9 : hG.SH.Repr t₉.mem (off (S s) oSt) (srcB V src srcLen) :=
    hG.congr t₈.mem t₉.mem (off (S s) oSt) _ (fun i hi => by
      obtain e := v₉ (oSt + i) (by omega_arith)
      simp only [view, ctrV] at e
      rw [ifn (by omega_arith)] at e
      rw [off_add]; exact e) hR8
  refine WP.seq (WP.mono (updT_ok P T hG b₉ (sy₉.trans sy₈) (dat := off (S s) oCtr) (len := 4) x3 x5 (by rw [x6]; rfl) x7
    (Covers.right (by rw [b₉.wr]; exact sc_cov P (by omega_arith))) (sdis (.inr (by omega_arith)) (by omega_arith) (by omega_arith))
    (sdis (.inl (by omega_arith)) (by omega_arith) (by omega_arith)) (cR_dis P (by omega_arith)))
    fun t₁₀ ⟨⟨b₁₀, g₁₀, s₁₀, r₁₀⟩, sy₁₀⟩ => ?_)
  obtain m₁₀ : ∀ r ∈ mg, t₁₀.gpr r = v.gpr r := fun r hr => by rw [g₁₀ r (pm r hr), m₉ r hr]
  obtain hctr : Spec.Rsa.bytesAt t₉.mem (off (S s) oCtr) 4 = Spec.Rsa.i2osp c 4 := by
    rw [bytesAt_view]
    refine (List.map_congr_left fun i hi => ?_).trans ((RsaOaep.range_map_getD (n := 4)
      (xs := Spec.Rsa.i2osp c 4) (by rw [Proof.Mgf1.i2osp_length])).trans
      (List.take_of_length_le (by rw [Proof.Mgf1.i2osp_length])))
    have := List.mem_range.mp hi
    rw [v₉ _ (by omega_arith), ctrV, ifp (by omega_arith), Nat.add_sub_cancel_left]
  obtain hml : (srcB V src srcLen).length = srcLen := by simp [srcB]
  obtain hR10 : hG.SH.Repr t₁₀.mem (off (S s) oSt) (srcB V src srcLen ++ Spec.Rsa.i2osp c 4) := by
    have := r₁₀ _ hR9 (by rw [x4, m₈ _ (by decide), I.r25, hml])
    exact hctr ▸ this
  -- `finalize`.
  refine WP.seq (WP.of_syms (wp_addi fun t₁₁ o₁₁ e₁₁ => wp_addi fun t₁₂ o₁₂ e₁₂ => wp_addi fun t₁₃ o₁₃ e₁₃ =>
    wp_addi fun t₁₄ o₁₄ e₁₄ => wp_nil fun sy₁₄ => ?_))
  obtain k₁₄ : Only [.r3, .r4, .r5, .r6] t₁₀ t₁₄ := (o₁₁.trans (o₁₂.trans (o₁₃.trans o₁₄))).mono
  obtain b₁₄ := b₁₀.only P k₁₄
  obtain hl4 : (srcB V src srcLen ++ Spec.Rsa.i2osp c 4).length = srcLen + 4 := by
    rw [List.length_append, hml, Proof.Mgf1.i2osp_length]
  refine WP.seq (WP.mono (finT_ok P T hG b₁₄ (sy₁₄.trans sy₁₀) (by rw [o₁₄.get .r3, o₁₃.get .r3, o₁₂.get .r3, e₁₁, b₁₀.r14])
    (by rw [o₁₄.get .r5, e₁₃, o₁₂.get .r14, o₁₁.get .r14, b₁₀.r14])
    (by rw [e₁₄, o₁₃.get .r14, o₁₂.get .r14, o₁₁.get .r14, b₁₀.r14])) fun t₁₅ ⟨⟨b₁₅, g₁₅, s₁₅, r₁₅⟩, _⟩ => ?_)
  obtain m₁₅ : ∀ r ∈ mg, t₁₅.gpr r = v.gpr r := fun r hr => by
    rw [g₁₅ r (pm r hr), k₁₄.gpr r (by revert r; decide), m₁₀ r hr]
  obtain hfh := r₁₅ _ (by rw [k₁₄.mem]; exact hR10) (by rw [hl4]; omega_arith)
    (by rw [o₁₄.get .r4, o₁₃.get .r4, e₁₂, o₁₁.get .r25, m₁₀ _ (by decide), I.r25, hl4, BitVec.ofNat_add])
  obtain hdig : ∀ j < G.D, view t₁₅.mem (S s) (oDig + j) =
      (Gs.hash (srcB V src srcLen ++ Spec.Rsa.i2osp c 4)).getD j 0 := fun j hj => by
    rw [hGh, hG.hashTake, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD,
      ← hfh, view, ← off_add]
    simp only [Spec.Sha256.bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show j < G.FD by omega_arith)]
    rfl
  -- Into `dst`.
  obtain hdc := Nat.min_le_left G.D (dstLen - c * G.D)
  obtain hn0 : 0 < min G.D (dstLen - c * G.D) := by omega_arith
  refine WP.seq (WP.seq (WP.mono (xorHeadT_ok T b₁₅ (G := G) (S := S s) (dst := dst) (dstLen := dstLen) (done := c * G.D)
    (by omega_arith) b₁₅.r14 (by rw [m₁₅ _ (by decide), I.r26]) (by rw [m₁₅ _ (by decide), I.r27])
    (by rw [m₁₅ _ (by decide), I.r29]) hc (by omega_arith)) fun t₁₆ ⟨k₁₆, x11, x12, x9⟩ => ?_))
  obtain b₁₆ := b₁₅.only P k₁₆
  refine WP.mono (xorLoop_ok (p := off (S s) (dst + c * G.D)) (q := off (S s) oDig) hn0 (by omega_arith) x11 x12 x9
    (fun j hj => by
      rw [off_add, k₁₆.rd, k₁₆.wr, b₁₅.wr, b₁₅.rd]; exact sc_inR P (by omega_arith) _)
    (sc_w P (by rw [k₁₆.wr, b₁₅.wr]) (by omega_arith))
    (fun j hj i hi => by
      rw [off_add, off_add]; exact Offset.add_ofNat_ne _ (by omega_arith) (by omega_arith) (by omega_arith))
    (fun i hi j hj hij => by
      rw [off_add, off_add]; exact Offset.add_ofNat_ne _ (by omega_arith) (by omega_arith) (by omega_arith)))
    fun t₁₇ ⟨k₁₇, x₁₇⟩ => ?_
  obtain b₁₇ : Base S vf s t₁₇ := b₁₆.wb P k₁₇ (by rw [xorAt_length]; omega_arith) x₁₇
  obtain m₁₇ : ∀ r ∈ mg, t₁₇.gpr r = v.gpr r := fun r hr => by
    rw [k₁₇.gpr r (by revert r; decide), k₁₆.gpr r (by revert r; decide), m₁₅ r hr]
  -- The next counter.
  refine WP.mono (nextCtrT_ok T b₁₇ (G := G) (c := c) (done := c * G.D) (dstLen := dstLen)
    (by rw [m₁₇ _ (by decide), I.r28])
    (by rw [m₁₇ _ (by decide), I.r29]) (by rw [m₁₇ _ (by decide), I.r27]) (by omega_arith) (by omega_arith))
    fun t₁₈ ⟨k₁₈, x28, x29, x12'⟩ hsy => ?_
  obtain hs1 : (c + 1) * G.D = c * G.D + G.D := Nat.succ_mul _ _
  refine ⟨by rw [x12', hs1], b₁₇.only P k₁₈, by rw [k₁₈.get .r24, m₁₇ _ (by decide), I.r24],
    by rw [k₁₈.get .r25, m₁₇ _ (by decide), I.r25], by rw [k₁₈.get .r26, m₁₇ _ (by decide), I.r26],
    by rw [k₁₈.get .r27, m₁₇ _ (by decide), I.r27], x28, by rw [x29, hs1], fun o ho => ?_, hsy.trans I.sy⟩
  -- `EM`'s place.
  obtain hold : view t₁₅.mem (S s) o = view v.mem (S s) o := by
    obtain e₁₅ := s₁₅ o (by omega_arith) (by simp; omega_arith)
    obtain e₁₀ := s₁₀ o (by omega_arith) (by simp; omega_arith)
    obtain e₉ := v₉ o (by omega_arith)
    obtain e₈ := s₈ o (by omega_arith) (by simp; omega_arith)
    obtain e₂ := s₂ o (by omega_arith) (by simp; omega_arith)
    simp only [ctrV] at e₉
    rw [ifn (by omega_arith)] at e₉
    simp only [view] at *
    rw [e₁₅, k₁₄.mem, e₁₀, e₉, e₈, k₇.mem, e₂, o₁.mem]
  obtain hv : view t₁₈.mem (S s) o = if dst + c * G.D ≤ o ∧ o < dst + c * G.D + min G.D (dstLen - c * G.D) then
      view v.mem (S s) o ^^^ (Gs.hash (srcB V src srcLen ++ Spec.Rsa.i2osp c 4)).getD (o - (dst + c * G.D)) 0
      else view v.mem (S s) o := by
    rw [k₁₈.mem, x₁₇, k₁₆.mem, view_wb _ _ (by rw [xorAt_length]; omega_arith) (by omega_arith), xorAt_length]
    split
    · rename_i hx
      rw [xorAt_getD _ _ _ (by omega_arith), off_add, off_add, show dst + c * G.D + (o - (dst + c * G.D)) = o by omega_arith,
        ← hold]
      simp only [view]
      rw [← hdig _ (by omega_arith)]
      simp only [view]
    · exact hold
  rw [hv]
  by_cases hx : dst + c * G.D ≤ o ∧ o < dst + c * G.D + min G.D (dstLen - c * G.D)
  · have hs2 : G.D * (c + 1) = c * G.D + G.D := by rw [Nat.mul_comm]; exact hs1
    obtain hs3 : G.D * c = c * G.D := Nat.mul_comm _ _
    obtain hq : (o - dst) / G.D = c := Nat.div_eq_of_lt_le (by omega_arith) (by omega_arith)
    obtain hr : (o - dst) % G.D = o - (dst + c * G.D) := by
      rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]; omega_arith
    rw [ifp hx, I.em o ho, mixV, mixV, ifn (by omega_arith), ifp (by rw [hs1]; omega_arith),
      Proof.Mgf1.mgf1_getD hGv _ (show o - dst < dstLen by omega_arith), hGl, hq, hr]
  · rw [ifn hx, I.em o ho, mixV, mixV]
    by_cases hy : dst ≤ o ∧ o < dst + min (c * G.D) dstLen
    · rw [ifp hy, ifp (by rw [hs1]; omega_arith)]
    · rw [ifn hy, ifn (by rw [hs1]; omega_arith)]

/-- `dst ⊕= MGF1(src, dstLen)` in `EM`'s place, from `src`, `srcLen`, `dst`
and `dstLen` in `r24`–`r27`. -/
theorem mgfXorT_ok {G : Hash} (hG : HashOK G) {f : Fns} {j : Nat} {p : Addr} (T : TabS G f j S s p)
    {Gs : Spec.Mgf1.Hash} (hGh : ∀ x, Gs.hash x = hG.SH.H.hash x)
    (hGl : Gs.len = G.D) (hGv : Proof.Mgf1.Valid Gs) {src srcLen dst dstLen : Nat}
    (hf : MFit src srcLen dst dstLen) {t : State} (h : Base S vf s t) (hsy : t.syms = s.syms)
    (h24 : t.gpr .r24 = off (S s) src)
    (h25 : t.gpr .r25 = BitVec.ofNat 64 srcLen) (h26 : t.gpr .r26 = off (S s) dst)
    (h27 : t.gpr .r27 = BitVec.ofNat 64 dstLen) :
    WP isa (mgfXorT f j) t fun t' => (Base S vf s t' ∧ ∀ o < oSt, view t'.mem (S s) o =
      mixV (view t.mem (S s)) (Spec.Mgf1.mgf1 Gs (srcB (view t.mem (S s)) src srcLen) dstLen) dst dstLen o) ∧
      t'.syms = s.syms := by
  have hpos := hf.pos
  have hD : 0 < G.D := hG.hD0
  refine WP.seq (WP.of_syms (wp_li (by decide) fun t₁ o₁ e₁ => wp_li (by decide) fun t₂ o₂ e₂ => wp_nil fun sy₂ => ?_))
  obtain k₂ : Only [.r28, .r29] t t₂ := (o₁.trans o₂).mono
  obtain I0 : MgfIT S vf s (view t.mem (S s)) (Spec.Mgf1.mgf1 Gs (srcB (view t.mem (S s)) src srcLen) dstLen) src srcLen
      dst dstLen G.D 0 t₂ :=
    ⟨h.only P k₂, by rw [k₂.get .r24, h24], by rw [k₂.get .r25, h25], by rw [k₂.get .r26, h26],
      by rw [k₂.get .r27, h27], by rw [o₂.get .r28, e₁], by rw [e₂, Nat.zero_mul],
      fun o _ => by rw [mixV, ifn (by omega_arith), k₂.mem], sy₂.trans hsy⟩
  refine WP.loop (M := isa) (fun n w => ∃ c, n = dstLen - c * G.D ∧ c * G.D < dstLen ∧
      MgfIT S vf s (view t.mem (S s)) (Spec.Mgf1.mgf1 Gs (srcB (view t.mem (S s)) src srcLen) dstLen) src srcLen dst
        dstLen G.D c w)
    ?_ (dstLen - 0 * G.D) t₂ ⟨0, rfl, by omega_arith, I0⟩
  rintro n w ⟨c, rfl, hc, I⟩
  refine WP.mono (roundT_ok P hG T hGh hGl hGv hf I hc) fun w' ⟨hcf, I'⟩ => ?_
  obtain hs1 : (c + 1) * G.D = c * G.D + G.D := Nat.succ_mul _ _
  by_cases h' : (c + 1) * G.D < dstLen
  · exact .inr ⟨by rw [eval_nonzero, hcf, decide_eq_true h'], _, by omega_arith, c + 1, rfl, h', I'⟩
  · exact .inl ⟨by rw [eval_nonzero, hcf, decide_eq_false h'], ⟨I'.base,
      fun o ho => by rw [I'.em o ho, Nat.min_eq_right (by omega_arith)]⟩, I'.sy⟩

end

end VG.Proof.RsaOaep.PPC64LE
